# Unforced 2D Flows Can Start Bounded and Speed Up Without Limit: Navier–Stokes over Time, Euler Instantly

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/PLFNB.BPMGS  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25770134  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25770133

## Abstract

We show that planar incompressible flows with bounded initial velocity can reach unbounded speed, for all viscosities as time goes to infinity, and without viscosity at once. First, for every viscosity $\nu\ge0$ we construct a smooth divergence-free velocity field of infinite energy on the plane, bounded together with all its derivatives, for which the solution of the unforced Navier–Stokes equations, or of the Euler equations if $\nu=0$, satisfies $`\|u(t)\|_{L^\infty}\ge c\log(2+t)`$ for all $t\ge0$. For the Navier–Stokes equations Gallay proved an upper bound that is linear in time, and knew of no example of unbounded growth. We also show that a bound for the mean energy on discs of radius $R$ at time $T$ by the supremum of the initial speed can hold only if $R$ is at least of order $T$. Second, we construct a compactly supported, continuous initial velocity and a weak solution of the Euler equations with these data and constant energy whose velocity is unbounded at almost every positive time. It is smooth away from one moving point, and it is the limit in energy of smooth exact solutions whose initial velocities converge uniformly. Both results use exact solutions of the Euler equations in which compactly supported vortices are nested, each inside the rigidly rotating core of the next larger one, so that they do not deform each other. At the initial time their velocities nearly cancel, and later they add up.

## Contents

- `paper/nested_vortices_unbounded_speed_v1.pdf`: the paper (v1, 11 pages).
- `paper/nested_vortices_unbounded_speed_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 22:35:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982219** (`2026-12-29 22:50:13 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
