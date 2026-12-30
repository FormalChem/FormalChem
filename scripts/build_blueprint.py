#!/usr/bin/env python3
"""Generate a deterministic Lean Blueprint source and offline dependency portal."""
from __future__ import annotations
import argparse, html, json, re, shutil, subprocess, sys, tempfile
from pathlib import Path
import yaml

import audit

ROOT = Path(__file__).resolve().parents[1]
BLOCK = re.compile(rb"^```ya?ml[ \t]*\n(.*?)^```[ \t]*$", re.M | re.S)
IMPORT = re.compile(r"(?m)^\s*(?:(?:public|meta|private)\s+)*import\s+([\w.']+)")
LEDGER_ROW = re.compile(r"^\|\s*\d+\s*\|\s*`([^`]+)`\s*\|", re.M)
LEDGER_TABLE = re.compile(r'<!-- generated:ledger-table:\w+:begin -->(.*?)<!-- generated:ledger-table:\w+:end -->', re.S)


def load():
    formal = yaml.safe_load((ROOT / 'formalization.yaml').read_text())
    semantic = yaml.safe_load((ROOT / 'catalog/semantic_metadata.yaml').read_text())['entries']
    if isinstance(semantic, list): semantic = {x['id']: x for x in semantic}
    audits = {}
    for raw in BLOCK.findall(audit.load_ledger_bytes(ROOT)):
        row = yaml.safe_load(raw)
        if isinstance(row, dict) and row.get('audit_kind') == 'catalog_entry':
            key = row.get('entry_id')
            if key and (key not in audits or int(row['record_id'].rsplit('-v', 1)[1]) > int(audits[key]['record_id'].rsplit('-v', 1)[1])):
                audits[key] = row
    ledger = ''.join(LEDGER_TABLE.findall((ROOT / 'docs/ASSUMPTION_LEDGER.md').read_text()))
    premise_names = LEDGER_ROW.findall(ledger)
    sources = {}
    for p in sorted((ROOT / 'FormalChem').rglob('*.lean')):
        mod = '.'.join(p.relative_to(ROOT).with_suffix('').parts)
        sources[mod] = {'path': p.relative_to(ROOT).as_posix(), 'imports': sorted(set(IMPORT.findall(p.read_text(encoding='utf-8'))))}
    rows = []
    for item in sorted(formal['entries'], key=lambda x: x['id']):
        if item.get('status') != 'proved': continue
        ident = item['id']; sem = semantic.get(ident, {}); audit_row = audits.get(ident, {})
        module = (item.get('verified_declarations') or [{}])[0].get('module')
        if not module:
            module = '.'.join(Path(item['path']).with_suffix('').parts)
        if module not in sources: raise ValueError(f'missing Lean module: {module}')
        rows.append({'id': ident, 'title': item.get('title', ident), 'domain': item.get('domain', 'Foundations'), 'path': item.get('path', sources[module]['path']), 'source': sources[module]['path'], 'module': module, 'status': item.get('status'), 'depth': sem.get('derivation_depth', 'L0_mathematical_foundation'), 'verdict': audit_row.get('verdict', 'unknown'), 'theorem': sem.get('primary_theorem', ''), 'reference': sem.get('rationale', ''), 'caveats': audit_row.get('caveats', []), 'imports': sources[module]['imports']})
    return formal, rows, sources, sorted(set(premise_names))


def esc(x):
    return re.sub(r'([\\&#%_$\{\}])', r'\\\1', str(x))


def render(formal, rows, sources, premises):
    domains = formal['domains']; out = ROOT / 'blueprint'
    manifest = {'title': formal.get('project', 'FormalChem') + ' Blueprint', 'authors': ['FormalChem contributors'], 'github': 'https://github.com/FormalChem/FormalChem', 'lean_version': formal.get('lean_version', ''), 'domains': domains, 'entries': len(rows), 'modules': len(sources)}
    outputs = {'blueprint.json': json.dumps(manifest, ensure_ascii=False, indent=2, sort_keys=True)+'\n', 'src/content.tex': '\\chapter{Overview}\n\\input{chapters/overview.tex}\n\n' + ''.join(f'\\input{{chapters/{d}.tex}}\n' for d in domains)}
    outputs['src/chapters/overview.tex'] = f"\\section{{Scope}}\nThe catalog contains {len(rows)} active proved entries across {len(set(r['domain'] for r in rows))} domains. The source tree contains {len(sources)} Lean modules.\\par\n\\section{{Premise-bearing structures}}\nThe assumption ledger records {len(premises)} premise-bearing structures.\\par\n"
    for domain in domains:
        lines = [f'% Generated from FormalChem metadata; domain: {domain}', f'\\chapter{{{esc(domain)}}}', '']
        domain_rows = [r for r in rows if r['domain'] == domain]
        represented = set()
        for r in domain_rows:
            represented.add(r['module']); deps = [x for x in r['imports'] if x in sources and x != r['module']]
            lines += [f"\\section{{{esc(r['title'])}}}", f"\\label{{{r['module']}}}", f"\\lean{{{r['module']}}}", r'\leanok']
            if deps: lines.append('\\uses{' + ','.join(deps) + '}')
            if r['theorem']: lines.append('\\proves{' + r['theorem'] + '}')
            lines.append('')
        for m in sorted(sources):
            if m in represented or m.split('.')[1] != domain: continue
            deps = [x for x in sources[m]['imports'] if x in sources and x != m]
            lines += [f"\\section{{{esc(m.rsplit('.', 1)[-1])}}}", f"\\label{{{m}}}", f"\\lean{{{m}}}", r'\leanok']
            if deps: lines.append('\\uses{' + ','.join(deps) + '}')
            lines.append('')
        outputs[f'src/chapters/{domain}.tex'] = '\n'.join(lines).rstrip()+'\n'
    outputs['README.md'] = '# FormalChem Blueprint\n\nLean Blueprint-compatible source chapters are in `src/`. Generate the standalone offline portal with `python3 -B scripts/build_blueprint.py --web-out blueprint/web`. Check generated source and metadata with `python3 -B scripts/build_blueprint.py --check`.\n'
    return out, outputs


def page(rows, sources, premises, graph=False):
    data = json.dumps({'rows': rows, 'sources': sources, 'premises': premises}, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    title = 'Dependency graph' if graph else 'FormalChem Blueprint'
    body = '<header><h1>Dependency graph</h1></header><main><div class="controls"><input id="q" placeholder="Search modules or entries"><select id="domain"><option value="">All domains</option></select><select id="verdict"><option value="">All verdicts</option><option>verified_faithful</option><option>verified_with_caveats</option><option>needs_revision</option><option>unknown</option></select><select id="depth"><option value="">All depths</option><option>L0</option><option>L1</option><option>L2</option><option>L3</option><option value="chemlib">Chemlib imports</option></select></div><div class="layout"><div class="graph"><svg id="svg" aria-label="Lean import dependency graph"><g id="scene"></g></svg></div><aside id="drawer"><h2>Select a module</h2><p>Module details and source links appear here.</p></aside></div></main>' if graph else '<header><h1>FormalChem Blueprint</h1><p>Interactive source and dependency portal — generated from the Lean library, semantic audit, and assumption ledger.</p></header><main><div class="stats" id="stats"></div><div class="controls"><input id="q" placeholder="Search entries, theorem, rationale"><select id="domain"><option value="">All domains</option></select><select id="verdict"><option value="">All verdicts</option><option>verified_faithful</option><option>verified_with_caveats</option><option>needs_revision</option><option>unknown</option></select><select id="depth"><option value="">All depths</option><option>L0</option><option>L1</option><option>L2</option><option>L3</option><option value="chemlib">Chemlib imports</option></select></div><section id="entries" class="cards"></section><p><a href="dep_graph.html">Explore interactive dependency graph →</a></p></main>'
    css = "*{box-sizing:border-box}body{margin:0;background:#f3f7f7;color:#173238;font:15px/1.55 system-ui,sans-serif}header{background:#123f46;color:#f3f8f7;padding:2rem max(5vw,1rem)}h1{font:600 clamp(2rem,4vw,3.4rem) Georgia,serif;margin:0}header p{color:#c7dddb}main{max-width:1300px;margin:auto;padding:1.4rem}.stats,.cards{display:grid;grid-template-columns:repeat(auto-fit,minmax(230px,1fr));gap:1rem}.card,.stat,#drawer{background:white;border:1px solid #d5e0e0;border-radius:9px;padding:1rem}.stat strong{display:block;font:2rem Georgia;color:#146474}.controls{display:flex;flex-wrap:wrap;gap:.6rem;margin:1rem 0}.controls input,.controls select{padding:.65rem;border:1px solid #9fb7b8;border-radius:6px;background:white;color:#173238}.badge{border-radius:99px;background:#e4eeee;color:#24515a;padding:.15rem .5rem;font-size:.75rem}.card h2{font:600 1.1rem Georgia}.card a,#drawer a{color:#116879}.muted{color:#5d7276}.layout{display:grid;grid-template-columns:1fr 320px;gap:1rem}.graph{height:72vh;min-height:460px;background:white;border:1px solid #d5e0e0;border-radius:9px;overflow:hidden}.graph svg{width:100%;height:100%}.node{cursor:pointer}.node rect{stroke:white;stroke-width:2}.node text{font-size:11px;fill:#173238}.edge{stroke:#9bb3b5;stroke-width:1;opacity:.7}@media(max-width:850px){.layout{grid-template-columns:1fr}.graph{height:60vh}}"
    js = r'''const D=__DATA__,rows=D.rows,src=D.sources;const q=document.querySelector('#q'),dom=document.querySelector('#domain'),ver=document.querySelector('#verdict'),dep=document.querySelector('#depth');[...new Set(rows.map(x=>x.domain))].sort().forEach(x=>{const o=document.createElement('option');o.value=x;o.textContent=x;dom.append(o)});const esc=s=>{const e=document.createElement('span');e.textContent=s||'';return e.innerHTML};function url(m){return 'https://github.com/FormalChem/FormalChem/blob/main/'+(src[m]?.path||'')};function filter(r){const query=q.value.toLowerCase();return(!query||[r.title,r.module,r.theorem,r.reference].join(' ').toLowerCase().includes(query))&&(!dom.value||r.domain===dom.value)&&(!ver.value||r.verdict===ver.value)&&(dep.value==='chemlib'?r.imports.some(x=>x.startsWith('Chemlib.')):!dep.value||r.depth.startsWith(dep.value))}if(document.querySelector('#entries')){document.querySelector('#stats').innerHTML=[['Domains',new Set(rows.map(r=>r.domain)).size],['Active entries',rows.length],['Lean modules',Object.keys(src).length],['Premise structures',D.premises.length],['Audit verdicts',new Set(rows.map(r=>r.verdict)).size]].map(x=>'<article class="stat"><strong>'+x[1]+'</strong>'+x[0]+'</article>').join('');function render(){document.querySelector('#entries').innerHTML=rows.filter(filter).map(r=>'<article class="card"><span class="badge">'+esc(r.domain)+'</span> <span class="badge">'+esc(r.depth.slice(0,2))+'</span> <span class="badge">'+esc(r.verdict)+'</span><h2>'+esc(r.title)+'</h2><p class="muted">'+esc(r.module)+'</p><p><b>Primary theorem:</b> '+esc(r.theorem)+'</p><p><b>Rationale:</b> '+esc(r.reference)+'</p><p><a target="_blank" rel="noopener" href="'+url(r.module)+'#L1">FormalChem source</a> · <a target="_blank" rel="noopener" href="https://github.com/FormalChem/chemlib/tree/main">Chemlib upstream</a></p></article>').join('')}[q,dom,ver,dep].forEach(x=>x.addEventListener('input',render));render()}else{const svg=document.querySelector('#svg'),scene=document.querySelector('#scene'),drawer=document.querySelector('#drawer'),mods=Object.keys(src).sort(),pos=new Map(),cols={};mods.forEach((m,i)=>{const d=m.split('.')[1]||'Other',c=cols[d]??(cols[d]=Object.keys(cols).length);pos.set(m,{x:40+c*190,y:35+(i%32)*25})});function el(tag,attrs){const n=document.createElementNS('http://www.w3.org/2000/svg',tag);for(const [k,v] of Object.entries(attrs))n.setAttribute(k,v);return n}mods.forEach(m=>(src[m].imports||[]).forEach(d=>{if(pos.has(d)){const a=pos.get(d),b=pos.get(m);scene.append(el('line',{x1:a.x+145,y1:a.y+9,x2:b.x,y2:b.y+9,class:'edge'}))}}));mods.forEach(m=>{const p=pos.get(m),r=rows.find(x=>x.module===m),g=el('g',{class:'node'}),rect=el('rect',{x:p.x,y:p.y,width:150,height:19,rx:5,fill:r?.verdict==='verified_faithful'?'#198b78':r?.verdict==='verified_with_caveats'?'#d58a31':'#788c90'}),text=el('text',{x:p.x+5,y:p.y+13});text.textContent=m.split('.').slice(-2).join('.').slice(0,24);g.dataset.module=m;g.append(rect,text);g.onclick=()=>{drawer.innerHTML='<h2>'+esc(m)+'</h2>'+(r?'<p>'+esc(r.title)+' · '+esc(r.verdict)+' · '+esc(r.depth)+'</p><p><b>Theorem:</b> '+esc(r.theorem)+'</p>':'<p>Library module</p>')+'<p><a target="_blank" rel="noopener" href="'+url(m)+'#L1">FormalChem source</a> · <a target="_blank" rel="noopener" href="https://github.com/FormalChem/chemlib/tree/main">Chemlib upstream docs</a></p>'};scene.append(g)});function filterGraph(){const query=q.value.toLowerCase();scene.querySelectorAll('.node').forEach(n=>{const r=rows.find(x=>x.module===n.dataset.module),m=n.dataset.module;n.style.display=(!query||m.toLowerCase().includes(query)||r?.title.toLowerCase().includes(query))&&(!dom.value||r?.domain===dom.value)&&(!ver.value||r?.verdict===ver.value)&&(dep.value==='chemlib'?(src[m].imports||[]).some(x=>x.startsWith('Chemlib.')):!dep.value||r?.depth.startsWith(dep.value))?'':'none'})}[q,dom,ver,dep].forEach(x=>x.addEventListener('input',filterGraph))}'''.replace('__DATA__', data)
    return f'<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>{title}</title><style>{css}</style></head><body>{body}<script>{js}</script></body></html>'


def build_web(rows, sources, premises, out):
    out.mkdir(parents=True, exist_ok=True)
    (out/'index.html').write_text(page(rows,sources,premises),encoding='utf-8')
    (out/'dep_graph.html').write_text(page(rows,sources,premises,True),encoding='utf-8')


def validate(rows,sources,premises):
    unknown=[r['id'] for r in rows if r['verdict']=='unknown']
    if unknown: raise ValueError('unknown semantic audit verdicts: '+', '.join(unknown))
    with tempfile.TemporaryDirectory() as tmp:
        out=Path(tmp);build_web(rows,sources,premises,out)
        for p in out.glob('*.html'):
            text=p.read_text();
            if re.search(r'href=["\'][^"\']+\.lean(?:#|["\'])',text): raise ValueError(f'broken local Lean link in {p.name}')
            if shutil.which('node'):
                m=re.search(r'<script>(.*?)</script>',text,re.S)
                result=subprocess.run(['node','--check'],input=m.group(1),text=True,capture_output=True)
                if result.returncode: raise ValueError('invalid JavaScript: '+result.stderr.strip())


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--check',action='store_true');ap.add_argument('--web-out',type=Path);args=ap.parse_args()
    try:
        formal,rows,sources,premises=load();out,files=render(formal,rows,sources,premises)
        if args.check:
            for rel,text in files.items():
                p=out/rel
                if not p.is_file() or p.read_text(encoding='utf-8')!=text: raise ValueError(f'generated artifact is stale: blueprint/{rel}')
            validate(rows,sources,premises)
        else:
            for rel,text in files.items(): p=out/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text,encoding='utf-8')
            if args.web_out: build_web(rows,sources,premises,args.web_out)
        print(f'Blueprint: entries={len(rows)} modules={len(sources)} premise_structures={len(premises)} source_files={len(files)} portal_files={0 if args.check or not args.web_out else 2}')
        return 0
    except (OSError,ValueError,KeyError,yaml.YAMLError) as e: print(f'Blueprint error: {e}',file=sys.stderr);return 1
if __name__=='__main__': raise SystemExit(main())
