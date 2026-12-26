# Explicit $\mathrm{Dic}_{24}$ Toroidal Orbifold Lift with Nonzero Pure-$G$ Worldsheet Anomaly (PC-8320, Revision 1)

This repository provides a complete, self-contained resolution (**Answer: No**) of **PC-8320** (*Does torus-sector cancellation rule out non-Abelian orbifold anomalies?*, posed from Fraiman, Larotonda, and Tartaglia, `arXiv:2607.15349`).

## Revision 1 Summary

Following reviewer feedback on `#7992`, this revision makes the following changes:

1. **Explicit vertex-operator lift on the entire $(6, 6)$ Narain lattice ($T^1 \times A_1 \times D_4$):** Specifies every lattice cocycle and state sign $u_g(p)$ on the base circle, the $A_1$ block (`s|m,w> = (-1)^{mw}|-w,-m>`, which gives $-1$ on the fixed left root $(1,-1)$), and both cosets $D_8 \sqcup (a + D_8)$ of the glued $D_4$ lattice, and verifies $r^{12} = 1$, $s^2 = r^6$, and $s r s^{-1} = r^{-1}$ on all lattice generators and the spinor coset representative $H$.
2. **Revised base-circle shift and total $S^3/Q_8$ anomaly phase:** Withdraws the shift-free cancellation claim (former Theorem 1), replaces the former two independent base-circle half-shifts (which cancelled the $T^5$ contribution) by a single null half-shift $V(g) = ((x(g) + y(g)) \bmod 2) e_m / 2$ of zero anomaly, identifies the exact enhanced $\mathrm{Spin}(8)_L \times \mathrm{Spin}(8)_R$ lift of the $D_4$ action, proves that the $A_1$ bosons are conjugate in $SU(2)_L \times SU(2)_R$ to a vector-like order-$2$ null shift (zero anomaly), rechecks all $24$ cyclic level-matching conditions using the actual current-algebra angles of the lifted action, and recomputes the total reduced $\eta$-phase on $X = S^3 / Q_8$:
   $$A(X) = \Big(-\frac{13}{8} - \frac{7}{8}\Big) - (-1 - 1) = -\frac{1}{2} \equiv \frac{1}{2} \pmod{1}, \qquad \exp(2\pi i A(X)) = -1,$$
   confirmed independently via $H^4(BQ_8; \mathbb{Z}) = \mathbb{Z}/8$ (net class $-4 c_2(\kappa)$) and Sylow restriction identifying the total anomaly class as $\Phi(g,h,k) = \frac{1}{2} x(g) y(h) y(k) \in H^3(\mathrm{Dic}_{24}; \mathbb{R}/\mathbb{Z})$.
3. **Revised genus-2 mapping-torus evaluation and scope:** Replaces the former base-circle partition-function genus-2 claim with the direct Wang-sequence / Bockstein pairing $\langle x \smile y^2, [M_\varphi] \rangle = 1 \pmod 2$ for $\varphi = T_c^2 T_{a_1}^{-2} T_{a_2}^{-2}$, giving anomaly phase $-1$. Outdated files from the initial submission (`lean/`, `lean_verification.log`, `verify_pc8320.py`) have been removed and replaced by `check_lift.py`, and the unrequired twisted-gravitino spectrum claim has been omitted.

## Quick Reproduction

Requires Python 3.9+ (pure standard library):

```bash
python3 -I -B check_lift.py
```

Expected output (matching [`check_output.txt`](check_output.txt)):

```text
A1 cocycle, D8 generators and H: OK
Spin(8) relations on both 16-state Fock spaces: OK
Q8 reduced contributions -13/8 -7/8 -1 -1 total -1/2
24 cyclic checks, 216 commuting pairs, bar pairing and 3-cocycle: OK
```

## Repository Contents

- [`PROOF.md`](PROOF.md) — Complete revised mathematical proof (Sections 1–6 and scope).
- [`paper.pdf`](paper.pdf) / [`paper/main.pdf`](paper/main.pdf) / [`paper.tex`](paper.tex) — Typeset LaTeX manuscript and source.
- [`check_lift.py`](check_lift.py) & [`check_output.txt`](check_output.txt) — Pure-stdlib exact integer/rational verification script and captured output.
- [`AI_TRAJECTORY.md`](AI_TRAJECTORY.md) & [`trace/session_trace.jsonl`](trace/session_trace.jsonl) — Sanitized chronological AI trajectory (initial derivation and Revision 1 repair).
- [`CITATION.cff`](CITATION.cff) & [`SHA256SUMS`](SHA256SUMS) — Citation metadata and SHA-256 manifest.
