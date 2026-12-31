# Security Policy

FormalChem is an open academic and formalization repository. We welcome private reports of security and integrity issues that affect the repository, its CI, or the trust boundary of its formalization artifacts.

## Reporting a Vulnerability

**Do not disclose vulnerability details in public Issues, Pull Requests, Discussions, commit comments, or any other public channel.**

Use GitHub Private Vulnerability Reporting:

1. Open the repository's **Security** tab.
2. Click **Report a vulnerability**.
3. Provide the affected files, workflows, or commit SHA, the impact, and minimal reproduction steps in the private advisory.

If **Report a vulnerability** is not available, contact the maintainers listed in `CODEOWNERS` / `GOVERNANCE.md` and state only that you need a private channel for a security report. Do not include vulnerability details in the public message.

## Scope

In scope:

- **CI and workflow supply chain**: GitHub Actions workflows (`ci.yml`, `review-gate.yml`, `docs-and-cache.yml`, `toolchain-compat.yml`), unpinned or compromised third-party actions, cache or artifact poisoning, secret exfiltration through logs or artifacts, and `REVIEW_SIGNING_KEY` handling.
- **Lean trust boundary and metaprogramming**: bypasses of stated kernel or type-checking assumptions, unintended or undisclosed axioms, abuse of `implemented_by` / `extern` / `native_decide` or elaborator and macro behavior that undermines theorem claims or CI verification, and discrepancies between verified claims and the checked artifacts.
- **Unintended private data or credential exposure**: tokens, private keys, signing keys, unpublished data, or private repository content accidentally committed, logged, cached, or published in artifacts.
- **Access control and release integrity**: protection bypasses, unauthorized changes to workflows, branch protection, rulesets, or release artifacts.

Out of scope:

- Mathematical errors, proof gaps, or correctness discussions without a security or integrity impact; please open a public Issue using the repository's Issue templates.
- Feature requests, scope proposals, or documentation typos.
- Issues already publicly documented or previously disclosed.
- Social engineering, physical access, or attacks against individual accounts.

## What to Include

- Affected file(s), workflow(s), or page(s) and the commit SHA.
- Description of the impact and whether sensitive data is already publicly exposed.
- Minimal reproduction steps or a proof of concept.
- Do not attach real secrets, private keys, or private data; describe the type and location only.

## Handling

- Maintainers acknowledge reports in the private advisory and assess impact.
- Fix, verification, and public disclosure timing are coordinated with the reporter in the private advisory.
- Please do not disclose details publicly before a fix is available and maintainers agree to disclosure.
- If credentials or private data may be exposed, maintainers rotate or revoke them first and keep an audit record.

## 中文维护者说明

- 本仓仅通过 GitHub Private Vulnerability Reporting 受理安全与完整性报告；若公开 Issue/PR 出现漏洞细节，按安全事件处理并引导至私密渠道，不在公开区讨论细节。
- 修复与披露时间由维护者（`CODEOWNERS` / `GOVERNANCE.md` 所列 `@hukq16`）在私密公告内协调。
- 需在仓库 `Settings -> Security -> Private vulnerability reporting` 开启私密漏洞报告入口。
