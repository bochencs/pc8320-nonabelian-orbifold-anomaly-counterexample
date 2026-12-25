# Torus-Sector Cancellation Does Not Rule Out Non-Abelian Orbifold Anomalies: An Admissible Dicyclic Toroidal Counterexample

This repository resolves **PC-8320** (*Does torus-sector cancellation rule out non-Abelian orbifold anomalies?*, posed in Fraiman, Larotonda, and Tartaglia, `arXiv:2607.15349`).

## Summary of Results

- **Answer: No.** Sectorwise preservation of a common supercharge by every commuting pair of twists, complete supersymmetry breaking by the full non-Abelian group $G$, split spin-lift compatibility, and ordinary cyclic level matching do **not** force the pure-$G$ worldsheet anomaly in $\mathrm{Hom}(\Omega_3^{\mathrm{Spin}}(BG), U(1))$ to vanish for general admissible four-dimensional Type II toroidal actions.
- **Pure-Twist Cancellation (`Theorem 1`)**: When $G$ acts purely by point-group rotations without momentum-winding shifts ($V(g) = 0$) and lifts to $SU(4)_L \times SU(4)_R$, the pure-$G$ worldsheet anomaly vanishes identically on $\Omega_3^{\mathrm{Spin}}(BG)$ (in agreement with the general pure point-group cancellation result of Tartaglia, `arXiv:2612.19257`, §3.1; here we provide a self-contained rank-4 $SU(4) \to SO(6)$ proof paired with machine-verified Chern-root and Gilkey $\eta$-identities on $X_{Q_8} = S^3 / Q_8$).
- **Explicit Admissible $\mathrm{Dic}_{24}$ Counterexample (`Theorems 2–5`)**: Unlike the symmetric-twist $Q_8$ shift-anomaly example of Tartaglia (`arXiv:2612.19257`, §5), which preserves global spacetime supersymmetry, resolving `PC-8320` (`arXiv:2607.15349`; see also Larotonda, Montero, and Tartaglia, `arXiv:2602.07113`) requires combining sectorwise supercharge preservation across all commuting pairs with complete global supersymmetry breaking by $G$. For the dicyclic group $G = \mathrm{Dic}_{24}$ of order $24$ acting asymmetrically on the decoupled even self-dual $(6, 6)$ Narain lattice $\Gamma^{6,6} = I\!I_{1,1} \oplus \Gamma^{5,5}(\Lambda_R(A_1) \oplus \Lambda_R(D_4))$ with half-lattice momentum and winding shifts $V(r^a s^b) = \frac{a\bmod 2}{2}e_m + \frac{b}{2}e_w$ on $I\!I_{1,1}$:
  1. All $216$ commuting pairs $(f, g) \in \mathrm{Dic}_{24}^2$ fix a common nonzero supercharge in $\mathbb{C}^8$ and yield zero one-loop torus partition function $\mathcal{Z}[f, g](\tau, \bar{\tau}) = 0$.
  2. The full group $\mathrm{Dic}_{24}$ fixes no nonzero supercharge and leaves no surviving twisted-sector massless gravitino.
  3. Both left and right spin-lift extensions split ($-I_4 \notin \rho_F^{L/R}(\mathrm{Dic}_{24})$).
  4. Every element $g \in \mathrm{Dic}_{24}$ satisfies ordinary cyclic level matching, and the worldsheet anomaly restricts to an exact coboundary on every cyclic subgroup $\langle g \rangle \le \mathrm{Dic}_{24}$.
  5. On the closed three-dimensional spin spherical space form $X_{Q_8} = S^3 / Q_8 \in \Omega_3^{\mathrm{Spin}}(B\mathrm{Dic}_{24})$ and on an explicit genus-2 Riemann-surface mapping torus, the pure-$G$ worldsheet anomaly phase equals $-1 \neq +1$.

## Package Contents

- `PROOF.md`: Complete mathematical proof of Theorems 1–5 and theorem-to-code correspondence table.
- `paper.tex`, `paper.pdf` (mirrored at `paper/main.tex`, `paper/main.pdf`): Publication manuscript and compiled date-stripped PDF.
- `AI_TRAJECTORY.md`, `trace/session_trace.jsonl`: Sanitized chronological AI trajectory summary and session event log.
- `lean/`: End-to-end Lean 4.35.0 + Mathlib `v4.35.0` formalization (`lean/PC8320.lean`, `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json`), compiled with `-DwarningAsError=true`, zero `sorry`, and zero `native_decide`.
- `lean_verification.log`: Compiler output and `#print axioms` audit for `lean/PC8320.lean`.
- `verify_pc8320.py`: Pure Python 3 standard-library verification script using exact cyclotomic arithmetic over $\mathbb{Q}(\zeta_{12})$ and seven negative tamper controls.
- `check_output.txt`: Standard output captured from `verify_pc8320.py`.
- `CITATION.cff`: Citation metadata.
- `SHA256SUMS`: SHA-256 checksums for all files in the package.

## Reproduction Commands

### 1. Pure-Python Standard-Library Verification (`< 15s`)

Run with Python 3.9+ using only standard-library modules:

```bash
python3 -I -B -W error verify_pc8320.py
```

### 2. Lean 4.35.0 Formal Verification

Inside `lean/` (with Lean `v4.35.0` and Mathlib `v4.35.0` fetched via `lake update` / `lake exe cache get`):

```bash
cd lean
lake env lean -DwarningAsError=true PC8320.lean
```

### 3. Manuscript Compilation and Checksum Validation

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
shasum -a 256 -c SHA256SUMS
```

## Verification Scope

All algebraic, lattice, unitary-representation, supercharge-preservation, supersymmetry-breaking, cyclic level-matching, bar-cycle group-cohomology ($H^3(\mathrm{Dic}_{24}; \mathbb{Q}/\mathbb{Z})$), and genus-2 mapping-class statements in Theorems 1–5 are formalized in `lean/PC8320.lean` (consolidated in `PC8320.pc8320_counterexample_main`, `PC8320.pure_twist_chern_identity`, `PC8320.pure_twist_gilkey_cancellation_Q8`, and `PC8320.genus2_mapping_class_anomaly`). The differential-topological identifications connecting the 3D Atiyah–Patodi–Singer reduced $\eta$-invariant to $\Omega_3^{\mathrm{Spin}}(BSU(4)) = 0$ and identifying $[X_{Q_8}] \in \Omega_3^{\mathrm{Spin}}(B\mathrm{Dic}_{24})$ with the odd homology generator $[z_{Q_8}] \in H_3(Q_8; \mathbb{Z})$ are proved analytically in `PROOF.md` and `paper.pdf` and cross-checked numerically and rationally in `verify_pc8320.py`.
