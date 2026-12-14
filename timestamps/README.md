# Timestamps

Each folder holds an RFC 3161 time-stamp token: a statement, signed by a public time-stamping authority
(DigiCert, `http://timestamp.digicert.com`), that a given SHA-256 hash existed at a given time.

For each stamp there are three files:

- `*.manifest`: one line per file, `sha256  size  path`. The token signs the SHA-256 of this file.
- `*.tsr`: the token.
- `*.json`: a summary (the manifest hash, the authority, the asserted time).

| Folder | Asserted time (GMT) | What the manifest covers |
|---|---|---|
| `first-run-2026-12-14/` | 14 Dec 2026, 16:54:20 | The working folder of the first kernel run: the `KC/*.lean` files published here, byte for byte, with their generator scripts and logs. |
| `independent-review-2026-12-14/` | 14 Dec 2026, 18:09:22 | The independent review's report, scripts and outputs. Those files are not in this repository. |
| `public-copy-2026-12-14/` | see its `.json` | This repository as first published, plus the compiled object files of the rebuild (not published). |

## Check a stamp yourself

1. Confirm the manifest hash: `shasum -a 256 <stamp>.manifest` equals `manifest_sha256` in the `.json`.
2. Confirm the token: `openssl ts -verify -digest <manifest_sha256> -in <stamp>.tsr -CAfile <DigiCert CA bundle>`,
   and read its time with `openssl ts -reply -in <stamp>.tsr -text`.
3. Confirm a file: `shasum -a 256 KC/Assembly.lean` equals its line in the manifest.

The manifests list some file names that are not published here (working notes, pilot logs). Their hashes are in
the manifest; their contents are not needed to check the files that are published.

A time-stamp shows that a file existed, unchanged, at a date. It is not a publication and not a review.
