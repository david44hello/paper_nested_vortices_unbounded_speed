# Unforced 2D Flows Can Start Bounded and Speed Up Without Limit: Navier–Stokes over Time, Euler Instantly

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/PLFNB.BPMGS  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25790352  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25770133  
**Hexagon Math:** https://hexagonmath.org/2612.11974

## Abstract

We show that a planar flow whose initial velocity and vorticity are bounded, left to itself, can speed up without limit. The best known upper bound for the speed is linear in time, and for the Navier–Stokes equations we know of no earlier example of unbounded growth. For any viscosity, and also for the Euler equations, we construct initial velocities of infinite energy, bounded together with all their derivatives, for which the maximal speed is at least $c\log(2+t)$ at every time $t\ge0$, with some $c>0$. For each fixed positive viscosity the speed is also unbounded in time for generic continuous initial velocities that vanish at infinity. If the initial vorticity is unbounded, the speed of an Euler flow can become infinite at once, even with finite energy. For generic continuous initial velocities of finite energy that vanish at infinity, there is exactly one weak solution whose energy never exceeds its initial value, and at every positive time its velocity is unbounded in every disc. Our explicit examples are built from nested vortices, each in the rigidly rotating core of the next larger one. Their velocities nearly cancel at the start and add up later.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_nested_vortices_unbounded_speed/tree/main/lean (checked with lake comparator and nanoda). All six numbered main results of version 1 of the paper (Theorems 1.1, 1.3 and 1.4, Corollary 1.2, Propositions 4.2 and 5.1) are proved across 8 compared statements in Lean 4 with no custom axioms. The five statements for the Euler equations are proved without external hypotheses. The three statements for positive viscosity take four published theorems on mild solutions of the Navier–Stokes equations as explicit hypotheses, which Lean does not prove; no step of this paper's own proof is assumed. These six results keep their statements and numbers in version 2. Theorems 1.5 and 1.6, Lemma 4.3, Proposition 5.3, Lemma 6.4, Propositions 6.5 and 6.6 and the new Section 7 discussion (including Conjecture 7.1) are new in version 2 and are not formalized.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_nested_vortices_unbounded_speed/

## Contents

- `paper/nested_vortices_unbounded_speed_v2.pdf`: the paper (v2, 27 pages).
- `paper/nested_vortices_unbounded_speed_v2.tex`: its LaTeX source.
- `paper/fig_speed_in_time.pdf, paper/fig_discs.pdf, paper/fig_loss_at_once.pdf, paper/fig_nested_vortices.pdf, paper/fig_computed.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nested_vortices_unbounded_speed/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_nested_vortices_unbounded_speed/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 22:35:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982219** (`2026-12-29 22:50:13 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nested_vortices_unbounded_speed/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_nested_vortices_unbounded_speed/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 12:05:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982305** (`2026-12-30 12:19:26 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nested_vortices_unbounded_speed/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_nested_vortices_unbounded_speed/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (62 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 02:53:32 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 02:53 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
