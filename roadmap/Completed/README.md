# Completed Roadmap Topics

This directory archives roadmap topics that have been completed and merged into the verified core library.

## When to archive a topic

Move a topic here once all of the following hold:

1. Every target theorem listed in the topic's acceptance criteria is proved with zero `sorry` under `standard_only` axioms in `FormalChem/<Domain>/`.
2. The new modules are registered in [`formalization.yaml`](../../formalization.yaml) with their `verified_declarations`, and `scripts/check_repo.py` and `scripts/docs_build.py --check` pass.
3. Independent semantic audit records are appended to [`docs/SEMANTIC_AUDIT.md`](../../docs/SEMANTIC_AUDIT.md) where the topic's criteria require them.
4. The topic is removed from the active index in [`roadmap/README.md`](../README.md) and marked complete in the roadmap table.

## How to archive

1. Move `roadmap/<Domain>/<Topic>/` to `roadmap/Completed/<Domain>/<Topic>/` with `git mv` so history is preserved.
2. Keep `README.md` in the archived directory and prepend a short **Completion Record** section containing:
   - the merge PR number and URL,
   - the merge commit SHA,
   - the list of `FormalChem/<Domain>/` modules that now implement the topic,
   - the `formalization.yaml` entry IDs registered for those modules,
   - any remaining out-of-scope items explicitly deferred to a new topic or to `FormalChem/FormalChem-Research`.
3. If the topic had a `Suggested.lean` or `metadata.toml`, keep them alongside the archived `README.md` with their status field updated to `completed`.
4. Update every relative link in the archived `README.md` (paths gain one extra `../` level) and remove or redirect links from the active roadmap index.

Nothing under `roadmap/` is compiled by `lake build` or registered in `formalization.yaml`; archiving is documentation bookkeeping only and never changes the verified theorem catalog.
