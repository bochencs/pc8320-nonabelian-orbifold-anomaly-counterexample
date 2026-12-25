# Torus-Sector Cancellation Does Not Rule Out Non-Abelian Orbifold Anomalies: An Admissible Dicyclic Toroidal Counterexample

## 1. Main Result and Summary

We resolve the open problem posed by Fraiman, Larotonda, and Tartaglia (2026, `arXiv:2607.15349`) for four-dimensional Type II string compactifications obtained from asymmetric actions of a finite non-Abelian group $G$ on a six-torus $T^6$:

> **Answer: No.** Sectorwise preservation of a common supercharge by every commuting pair of twists, complete supersymmetry breaking by the full group $G$, split spin-lift compatibility, and ordinary cyclic level matching do **not** force the remaining pure-$G$ worldsheet anomaly in $\mathrm{Hom}(\Omega_3^{\mathrm{Spin}}(BG), U(1))$ to vanish for general admissible toroidal actions.

We establish a complete structural dichotomy separating shift-free point-group actions from general toroidal space-group actions:

1. **Pure-Twist Cancellation (Theorem 1 — `PC8320.pure_twist_chern_identity`, `PC8320.pure_twist_gilkey_cancellation_Q8`)**: When $G$ acts purely by point-group rotations without momentum-winding shifts ($v_L = v_R = 0$) and lifts to $\rho_F = (\rho_F^L, \rho_F^R) : G \to SU(4)_L \times SU(4)_R$, the pure-$G$ worldsheet anomaly vanishes identically on every closed three-dimensional spin manifold $X$ with a flat $G$-bundle, as established for general pure point-group Type II asymmetric orbifolds by Tartaglia (`arXiv:2612.19257`, §3.1). Here we provide a self-contained rank-4 $SU(4) \to SO(6)$ proof via $\Omega_3^{\mathrm{Spin}}(BSU(4)) = 0$, the exact rank-4 Chern-root identity $\mathrm{ch}_2(\Lambda^2 E) = 2\,\mathrm{ch}_2(E)$, and Kramers doubling of the three-dimensional Euclidean Dirac operator coupled to a real $SO(6)$ bundle, together with machine-verified Chern-root and Gilkey $\eta$-identities on $X_{Q_8} = S^3 / Q_8$.
2. **Explicit Admissible Counterexample with Momentum-Winding Shifts (Theorems 2–5 — `PC8320.pc8320_counterexample_main`)**: Unlike the symmetric-twist $Q_8$ shift-anomaly example of Tartaglia (`arXiv:2612.19257`, §5), which preserves global spacetime supersymmetry, resolving the open problem of Fraiman, Larotonda, and Tartaglia (`arXiv:2607.15349`) requires simultaneously satisfying sectorwise supercharge preservation across all commuting pairs and complete global supersymmetry breaking by $G$. For general toroidal space-group actions acting by twists and momentum-winding shifts on the even self-dual $(6, 6)$ Narain lattice $\Gamma^{6,6}$, we construct an explicit admissible broken-supersymmetry model with the dicyclic group $G = \mathrm{Dic}_{24}$ of order $24$ acting on
   $$\Gamma^{6,6} = I\!I_{1,1} \oplus \Gamma^{5,5}\bigl(\Lambda_R(A_1) \oplus \Lambda_R(D_4)\bigr).$$
   Every commuting pair $(f, g) \in \mathrm{Dic}_{24}^2$ fixes a common supercharge and produces zero one-loop torus partition function $\mathcal{Z}[f, g](\tau, \bar{\tau}) = 0$. The full group $\mathrm{Dic}_{24}$ fixes no supercharge and admits no surviving twisted-sector massless gravitino. Both left and right spin-lift extensions split ($w_2(\rho_B^L) = w_2(\rho_B^R) = 0$). Every element $g \in \mathrm{Dic}_{24}$ satisfies ordinary cyclic level matching, and the worldsheet anomaly phase is $+1$ on every cyclic subgroup $\Omega_3^{\mathrm{Spin}}(B\langle g \rangle)$. Yet on the closed three-dimensional spin spherical space form $X_{Q_8} = S^3 / Q_8$ (with flat $\mathrm{Dic}_{24}$-bundle induced by the inclusion $Q_8 = \langle r^3, s \rangle \hookrightarrow \mathrm{Dic}_{24}$), as well as on an explicit genus-2 Riemann-surface mapping torus, the pure-$G$ worldsheet anomaly phase evaluates to
   $$\exp\bigl(2\pi i\,\mathcal{A}[X_{Q_8}]\bigr) = -1 \neq +1.$$

---

## 2. Universal Pure-Twist Anomaly Cancellation

Consider first a shift-free asymmetric point-group action $(\theta_L, \theta_R) : G \to SO(6)_L \times SO(6)_R$ admitting a spin lift $\rho_F = (\rho_F^L, \rho_F^R) : G \to \mathrm{Spin}(6)_L \times \mathrm{Spin}(6)_R \cong SU(4)_L \times SU(4)_R$. Under the double cover $\pi : SU(4) \to SO(6)$, the complexified six-dimensional vector representation is canonically isomorphic to the exterior square of the fundamental four-dimensional representation:
$$\rho_B^L \otimes_{\mathbb{R}} \mathbb{C} \cong \Lambda^2 \rho_F^L, \qquad \rho_B^R \otimes_{\mathbb{R}} \mathbb{C} \cong \Lambda^2 \rho_F^R.$$

For a shift-free action, the pure-$G$ worldsheet anomaly evaluated on a closed three-dimensional spin manifold $X$ equipped with a flat $G$-bundle is given in $\mathbb{R}/\mathbb{Z}$ by
$$\mathcal{A}_{\mathrm{twist}}[X] = \left(\widetilde{\eta}(\rho_F^L, X) - \frac{1}{2}\widetilde{\eta}(\Lambda^2 \rho_F^L, X)\right) - \left(\widetilde{\eta}(\rho_F^R, X) - \frac{1}{2}\widetilde{\eta}(\Lambda^2 \rho_F^R, X)\right),$$
where $\widetilde{\eta}(\rho, X) = \xi(\rho, X) - (\dim \rho)\,\xi(\mathbf{1}, X)$ denotes the reduced Dai–Freed invariant $\xi(\rho, X) = \frac{1}{2}(\eta_{\mathrm{APS}}(\mathcal{D}_\rho) + \dim \ker \mathcal{D}_\rho)$ normalized so that a single two-dimensional complex Weyl fermion contributes $+\widetilde{\eta}(\rho, X) \pmod{1}$.

### Theorem 1 (Pure-Twist Cancellation — `PC8320.pure_twist_chern_identity`, `PC8320.pure_twist_gilkey_cancellation_Q8`)
*Let $\rho : G \to SU(4)$ be any homomorphism from a finite group $G$ into $SU(4)$. Then:*
1. *For any elements $x_1, x_2, x_3, x_4$ in a commutative ring satisfying $x_1 + x_2 + x_3 + x_4 = 0$,*
   $$\sum_{1 \le p < q \le 4} (x_p + x_q)^2 = 2 \sum_{p=1}^4 x_p^2.$$
2. *On every closed three-dimensional spin manifold $X$ with a flat $G$-bundle, $\widetilde{\eta}(\rho, X) - \frac{1}{2}\widetilde{\eta}(\Lambda^2 \rho, X) \in \mathbb{Z}$. In particular, for the left and right pure-twist representations of $\mathrm{Dic}_{24}$ evaluated on $X_{Q_8} = S^3 / Q_8$ via the Gilkey spherical-space-form formula,*
   $$\widetilde{\eta}(\rho_F^L, X_{Q_8}) - \frac{1}{2}\widetilde{\eta}(\Lambda^2 \rho_F^L, X_{Q_8}) = -\frac{15}{8} + \frac{7}{8} = -1 \in \mathbb{Z},$$
   $$\widetilde{\eta}(\rho_F^R, X_{Q_8}) - \frac{1}{2}\widetilde{\eta}(\Lambda^2 \rho_F^R, X_{Q_8}) = -1 + 1 = 0 \in \mathbb{Z}.$$

**Proof.**
For Statement 1, expand the sum of the six pairwise squares:
$$\sum_{1 \le p < q \le 4} (x_p + x_q)^2 = 3 \sum_{p=1}^4 x_p^2 + 2 \sum_{1 \le p < q \le 4} x_p x_q = 2 \sum_{p=1}^4 x_p^2 + \left(\sum_{p=1}^4 x_p\right)^2 = 2 \sum_{p=1}^4 x_p^2.$$
For Statement 2, the classifying map $f : X \to BG$ composes with $B\rho : BG \to BSU(4)$ to define a class $[X, B\rho \circ f] \in \Omega_3^{\mathrm{Spin}}(BSU(4))$. Because $SU(4)$ is connected with $\pi_1(SU(4)) = \pi_2(SU(4)) = 0$, the classifying space $BSU(4)$ is $3$-connected, so $H_p(BSU(4); A) = 0$ for $1 \le p \le 3$ and any coefficient group $A$. In the Atiyah–Hirzebruch spectral sequence $E^2_{p,q} = H_p(BSU(4); \Omega_q^{\mathrm{Spin}}(\mathrm{pt})) \Rightarrow \Omega_{p+q}^{\mathrm{Spin}}(BSU(4))$, every entry with $p + q = 3$ vanishes because $\Omega_3^{\mathrm{Spin}}(\mathrm{pt}) = 0$ and $H_1 = H_2 = H_3 = 0$. Thus $\Omega_3^{\mathrm{Spin}}(BSU(4)) = 0$.

Consequently, there exists a compact four-dimensional spin manifold $W$ with $\partial W = X$ over which the flat $SU(4)$-bundle $E_\rho$ extends to a smooth $SU(4)$-bundle $\mathcal{E} \to W$ equipped with a real structure on $\Lambda^2 \mathcal{E} \cong \mathcal{E}_{\mathbb{R}} \otimes_{\mathbb{R}} \mathbb{C}$. By the Atiyah–Patodi–Singer index theorem on $W$,
$$\mathrm{Ind}(\mathcal{D}_{\mathcal{E} - 4\mathbf{1}}) = \int_W \hat{A}(TW)\,\mathrm{ch}(\mathcal{E} - 4\mathbf{1}) - \widetilde{\eta}(\rho, X),$$
$$\mathrm{Ind}(\mathcal{D}_{\Lambda^2 \mathcal{E} - 6\mathbf{1}}) = \int_W \hat{A}(TW)\,\mathrm{ch}(\Lambda^2 \mathcal{E} - 6\mathbf{1}) - \widetilde{\eta}(\Lambda^2 \rho, X).$$
Since $c_1(\mathcal{E}) = 0$, Statement 1 implies $\mathrm{ch}_2(\Lambda^2 \mathcal{E}) = 2\,\mathrm{ch}_2(\mathcal{E})$, so the two four-form integrands cancel:
$$\int_W \hat{A}(TW)\,\mathrm{ch}(\mathcal{E} - 4\mathbf{1}) - \frac{1}{2}\int_W \hat{A}(TW)\,\mathrm{ch}(\Lambda^2 \mathcal{E} - 6\mathbf{1}) = \int_W \mathrm{ch}_2(\mathcal{E}) - \frac{1}{2}\int_W 2\,\mathrm{ch}_2(\mathcal{E}) = 0.$$
Furthermore, in three-dimensional Euclidean signature the spinor bundle $\mathbb{S}_3$ is pseudoreal ($SU(2)$), and in four-dimensional Euclidean signature $\mathbb{S}_4^\pm$ are pseudoreal ($SU(2)_L \times SU(2)_R$). Tensoring with the real $SO(6)$ bundle $\mathcal{E}_{\mathbb{R}}$ furnishes an antilinear symmetry $J$ with $J^2 = -1$ commuting with $\mathcal{D}_{\Lambda^2 \mathcal{E}}$ on both $X$ and $W$. By Kramers doubling, $\mathrm{Ind}(\mathcal{D}_{\Lambda^2 \mathcal{E} - 6\mathbf{1}}) \in 2\mathbb{Z}$ is an even integer. Dividing the second APS equation by $2$ and subtracting from the first yields $\widetilde{\eta}(\rho, X) - \frac{1}{2}\widetilde{\eta}(\Lambda^2 \rho, X) \in \mathbb{Z}$. Direct evaluation of Gilkey's formula $\eta(\sigma, S^3/\tau(Q_8)) = \frac{1}{8}\sum_{g \in Q_8 \setminus \{1\}} \mathrm{Tr}(\sigma(g)) / \det(\tau(g) - I_2)$ confirms the exact rational values on $X_{Q_8}$. $\square$

---

## 3. Construction of the Admissible $\mathrm{Dic}_{24}$ Toroidal Counterexample

Theorem 1 shows that any nontrivial pure-$G$ worldsheet anomaly must arise from asymmetric momentum and winding shifts in the toroidal space group (`arXiv:2607.15349`, Eq. (2.1)):
$$g\,|p_L, p_R\rangle = \exp\!\Bigl(2\pi i\bigl(-v_L(g)\cdot p_L + v_R(g)\cdot p_R\bigr)\Bigr)\,|\theta_L(g) p_L,\, \theta_R(g) p_R\rangle.$$
Notice that this space-group class is precisely the class of toroidal actions in which ordinary cyclic level matching (`arXiv:2607.15349`, Eq. (2.5)) is a nontrivial constraint.

### 3.1 Group Presentation and Abelianization
Let $G = \mathrm{Dic}_{24}$ be the dicyclic group of order $24$ (`SmallGroup(24, 4)`):
$$\mathrm{Dic}_{24} = \langle r, s \mid r^{12} = 1,\; s^2 = r^6,\; s^{-1} r s = r^{-1} \rangle.$$
Every element has a unique normal form $g = r^a s^b$ with $a \in \{0, 1, \dots, 11\}$ and $b \in \{0, 1\}$, obeying the group law
$$(r^{a_1} s^{b_1})(r^{a_2} s^{b_2}) = \begin{cases}
r^{(a_1 + a_2) \bmod 12} s^{b_2}, & b_1 = 0, \\
r^{(a_1 - a_2) \bmod 12} s, & b_1 = 1,\; b_2 = 0, \\
r^{(a_1 + 6 - a_2) \bmod 12}, & b_1 = 1,\; b_2 = 1.
\end{cases}$$
The commutator subgroup is $[\mathrm{Dic}_{24}, \mathrm{Dic}_{24}] = \langle r^2 \rangle \cong \mathbb{Z}_6$, and the abelianization map $\Pi = (\Pi_1, \Pi_2) : \mathrm{Dic}_{24} \twoheadrightarrow \mathbb{Z}_2 \times \mathbb{Z}_2$ is the surjective group homomorphism
$$\Pi(r^a s^b) = \bigl(a \bmod 2,\; b\bigr) \in \{0, 1\}^2.$$
The Sylow $2$-subgroup of $\mathrm{Dic}_{24}$ is the quaternion subgroup $Q_8 = \langle i_{\mathrm{dic}}, j_{\mathrm{dic}} \rangle$ generated by $i_{\mathrm{dic}} := r^3$ and $j_{\mathrm{dic}} := s$ (with $k_{\mathrm{dic}} := r^3 s$ and $-1_{\mathrm{dic}} := r^6$), on which $\Pi|_{Q_8} : Q_8 \twoheadrightarrow Q_8 / \{\pm 1\} \cong \mathbb{Z}_2 \times \mathbb{Z}_2$.

### 3.2 Even Self-Dual $(6, 6)$ Narain Lattice and Space-Group Action
Take the six-torus $T^6 = S^1 \times T^5$ at the decoupled enhanced-symmetry point whose momentum-winding lattice is the orthogonal direct sum
$$\Gamma^{6,6} = I\!I_{1,1} \oplus \Gamma^{5,5}\bigl(\Lambda_R(A_1) \oplus \Lambda_R(D_4)\bigr) \subset \mathbb{R}^{6,6}$$
with Lorentzian inner product $(P, P')_{\mathrm{Lor}} = p_R \cdot p_R' - p_L \cdot p_L'$. Here:
- $I\!I_{1,1}$ on coordinates $(x_{L,0}, x_{R,0})$ has $\mathbb{Z}$-basis $e_m = (\frac{1}{\sqrt{2}}, \frac{1}{\sqrt{2}})$ and $e_w = (-\frac{1}{\sqrt{2}}, \frac{1}{\sqrt{2}})$ with Gram matrix $U = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$;
- $\Gamma^{5,5}(\Lambda_5) = \{(p_L, p_R) \in \Lambda_5^* \times \Lambda_5^* : p_L - p_R \in \Lambda_5\}$ on coordinates $1, \dots, 5$ is glued from the rank-5 even root lattice $\Lambda_5 = \Lambda_R(A_1) \oplus \Lambda_R(D_4)$, with $\mathbb{Z}$-basis consisting of $(\alpha_1, 0), \dots, (\alpha_5, 0)$ (simple roots of $A_1 \oplus D_4$) and $(\mu_1, \mu_1), \dots, (\mu_5, \mu_5)$ (dual fundamental weights of $A_1^* \oplus D_4^*$).

In this 12-element $\mathbb{Z}$-basis, the Lorentzian Gram matrix is the explicit $12 \times 12$ integer matrix $G_{12}$ defined in `PC8320.G12`:
$$G_{12} = \begin{pmatrix} U & 0 & 0 \\ 0 & -C_{A_1 \oplus D_4} & -I_5 \\ 0 & -I_5 & 0 \end{pmatrix}, \qquad C_{A_1 \oplus D_4} = \begin{pmatrix} 2 & 0 & 0 & 0 & 0 \\ 0 & 2 & -1 & 0 & 0 \\ 0 & -1 & 2 & -1 & -1 \\ 0 & 0 & -1 & 2 & 0 \\ 0 & 0 & -1 & 0 & 2 \end{pmatrix}.$$

On $\mathbb{R}^{6,6}$, define the crystallographic $SO(6)_L \times SO(6)_R$ twists on generators by $\theta_L(r) = \mathrm{diag}(I_2, M_i)$, $\theta_L(s) = \mathrm{diag}(I_2, M_j)$ (where $M_i, M_j \in W(D_4) \cap SO(4)$ are the standard $4 \times 4$ signed-permutation matrices of left quaternion multiplication on $D_4$), and
$$\theta_R(r) = \begin{pmatrix} 1 & 0 & 0 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 & 0 & 0 \\ 0 & 0 & 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 & 1 & 0 \\ 0 & 0 & 0 & 0 & 0 & 1 \\ 0 & 0 & 0 & 1 & 0 & 0 \end{pmatrix}, \qquad
\theta_R(s) = \begin{pmatrix} 1 & 0 & 0 & 0 & 0 & 0 \\ 0 & -1 & 0 & 0 & 0 & 0 \\ 0 & 0 & -1 & 0 & 0 & 0 \\ 0 & 0 & 0 & -1 & 0 & 0 \\ 0 & 0 & 0 & 0 & 0 & -1 \\ 0 & 0 & 0 & 0 & -1 & 0 \end{pmatrix}.$$
Notice that on the $D_4$ block (coordinates $2, \dots, 5$), $\theta_R(r)$ has $0$ minus signs and $\theta_R(s)$ has $4$ minus signs (both even, hence in $W(D_4)$, acting trivially on $D_4^* / D_4 \cong \mathbb{Z}_2 \times \mathbb{Z}_2$), while on the $A_1$ coordinate $1$, $-1$ acts trivially on $A_1^* / A_1 \cong \mathbb{Z}_2$. Consequently, every $(\theta_L(g), \theta_R(g))$ preserves $\Gamma^{6,6}$ and is represented in the $\mathbb{Z}$-basis of $\Gamma^{6,6}$ by an integer matrix $A_g = A_r^a A_s^b \in GL(12, \mathbb{Z})$ (`PC8320.latAct`).

Equip each element $g = r^a s^b \in \mathrm{Dic}_{24}$ with the half-lattice momentum-winding shift vector supported solely on the decoupled $I\!I_{1,1}$ circle:
$$V(r^a s^b) = \frac{\Pi_1(g)}{2}\,e_m + \frac{\Pi_2(g)}{2}\,e_w = \frac{a \bmod 2}{2}\,e_m + \frac{b}{2}\,e_w \in \frac{1}{2} I\!I_{1,1}.$$

### Theorem 2 (Exact Lattice Isometry and Space-Group Action — `PC8320.dic24_presentation_and_nonabelian`, `PC8320.G12_even_unimodular_isometric_II66`, `PC8320.latAct_mul`, `PC8320.latAct_preserves_G12`, `PC8320.space_group_hom_mod2`)
1. *$\mathrm{Dic}_{24}$ is a finite non-Abelian group of order $24$.*
2. *$G_{12}$ is symmetric with even diagonal entries, and the unimodular integer matrix $P_{12} \in GL(12, \mathbb{Z})$ (`PC8320.P12`, with integer inverse $P_{12}^{-1}$) satisfies $P_{12} G_{12} P_{12}^T = I\!I_{6,6} = U^{\oplus 6}$. Thus $\Gamma^{6,6}$ is an even unimodular Lorentzian lattice of signature $(6, 6)$.*
3. *The map $g \mapsto A_g$ is a group homomorphism $\mathrm{Dic}_{24} \to O(G_{12}; \mathbb{Z})$ satisfying $A_{gh} = A_g A_h$ and $A_g^T G_{12} A_g = G_{12}$ for all $g, h \in \mathrm{Dic}_{24}$.*
4. *Because $A_h$ acts as $I_2$ on the $I\!I_{1,1}$ sublattice, $A_h V(g) = V(g)$ for all $g, h \in \mathrm{Dic}_{24}$, and $A_h^{-1} V(g) + V(h) - V(gh) \in \Gamma^{6,6}$ for all $g, h \in \mathrm{Dic}_{24}$. Thus $(A_g, V(g))$ defines an exact group action of $\mathrm{Dic}_{24}$ on $\Gamma^{6,6}$ (which lifts non-projectively to the Frenkel–Kac vertex operator algebra $\mathcal{V}_{\Gamma^{6,6}}$).*

**Proof.**
Write $C_{A_1 \oplus D_4} = B_5 + B_5^T$ with $B_5$ upper-triangular integral (`diag(B_5) = (1,1,1,1,1)`). Direct matrix multiplication verifies that $\begin{pmatrix} I_5 & -B_5 \\ 0 & -I_5 \end{pmatrix} \begin{pmatrix} -(B_5+B_5^T) & -I_5 \\ -I_5 & 0 \end{pmatrix} \begin{pmatrix} I_5 & 0 \\ -B_5^T & -I_5 \end{pmatrix} = \begin{pmatrix} 0 & I_5 \\ I_5 & 0 \end{pmatrix}$, and permuting coordinates yields $P_{12} G_{12} P_{12}^T = I\!I_{6,6}$ with $P_{12} P_{12}^{-1} = I_{12}$. Since $I\!I_{6,6}^2 = I_{12}$, $G_{12}$ is invertible over $\mathbb{Z}$ with $|\det G_{12}| = 1$. On the generators $A_r, A_s$, direct integer matrix arithmetic verifies $A_r^{12} = I_{12}$, $A_s^2 = A_r^6$, $A_s A_r = A_r^{11} A_s$, $A_r^T G_{12} A_r = G_{12}$, and $A_s^T G_{12} A_s = G_{12}$, extending to all $g, h \in \mathrm{Dic}_{24}$ by the dicyclic group relations. Finally, $A_r$ and $A_s$ have top-left $2 \times 2$ block $I_2$ and top-right $2 \times 10$ block $0$, so $A_h^{-1} V(g) = V(g)$, and $V(g) + V(h) - V(gh) = \bigl(\frac{\Pi_1(g)+\Pi_1(h)-\Pi_1(gh)}{2}\bigr) e_m + \bigl(\frac{\Pi_2(g)+\Pi_2(h)-\Pi_2(gh)}{2}\bigr) e_w \in \mathbb{Z} e_m \oplus \mathbb{Z} e_w \subset \Gamma^{6,6}$ because $\Pi$ is a homomorphism into $(\mathbb{Z}_2)^2$. $\square$

---

## 4. Supercharge Representation, Spin-Lift Splitting, Sectorwise Cancellation, and Supersymmetry Breaking

Let $\omega = e^{2\pi i / 3} = \frac{-1 + i\sqrt{3}}{2} \in \mathbb{C}$. Define $\rho_F = (\rho_F^L, \rho_F^R) : \mathrm{Dic}_{24} \to SU(4)_L \times SU(4)_R$ on the eight spacetime supercharges $(\mathbf{4}, \mathbf{1}) \oplus (\mathbf{1}, \mathbf{4})$ by
$$\rho_F^L(r) = \begin{pmatrix} 1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \\ 0 & 0 & i & 0 \\ 0 & 0 & 0 & -i \end{pmatrix}, \qquad
\rho_F^L(s) = \begin{pmatrix} -1 & 0 & 0 & 0 \\ 0 & -1 & 0 & 0 \\ 0 & 0 & 0 & -1 \\ 0 & 0 & 1 & 0 \end{pmatrix},$$
$$\rho_F^R(r) = \begin{pmatrix} \omega & 0 & 0 & 0 \\ 0 & \omega^2 & 0 & 0 \\ 0 & 0 & \omega & 0 \\ 0 & 0 & 0 & \omega^2 \end{pmatrix}, \qquad
\rho_F^R(s) = \begin{pmatrix} 0 & 1 & 0 & 0 \\ 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 1 \\ 0 & 0 & 1 & 0 \end{pmatrix},$$
and $\rho_F^{L/R}(r^a s^b) = \rho_F^{L/R}(r)^a \rho_F^{L/R}(s)^b$.

### Theorem 3 (Supercharge Compatibility, Sectorwise Cancellation, and Complete SUSY Breaking — `PC8320.rhoF_mul`, `PC8320.rho_in_SU4`, `PC8320.rhoF_injective`, `PC8320.spin_lift_no_minus_id`, `PC8320.spin_lift_boson_trace_compat`, `PC8320.commuting_pair_common_supercharge`, `PC8320.no_global_supercharge`, `PC8320.no_twisted_gravitino`)
1. *$\rho_F : \mathrm{Dic}_{24} \to SU(4)_L \times SU(4)_R$ is an injective unitary group homomorphism with $\det \rho_F^L(g) = \det \rho_F^R(g) = 1$ for all $g \in \mathrm{Dic}_{24}$.*
2. *The induced exterior-square representations match the crystallographic twists: $\mathrm{Tr}(\Lambda^2 \rho_F^L(g)) = \mathrm{Tr}(\theta_L(g))$ and $\mathrm{Tr}(\Lambda^2 \rho_F^R(g)) = \mathrm{Tr}(\theta_R(g))$ for all $g \in \mathrm{Dic}_{24}$ (hence $\Lambda^2 \rho_F^{L/R} \cong \theta_{L/R} \otimes_{\mathbb{R}} \mathbb{C}$ by semisimplicity).*
3. *Neither $-I_4 \in SU(4)_L$ nor $-I_4 \in SU(4)_R$ lies in the image of $\mathrm{Dic}_{24}$. Thus the spin-lift extensions split as $G_F^L \cong Q_8 \times \mathbb{Z}_2 = G_B^L \times \mathbb{Z}_2$ and $G_F^R \cong S_3 \times \mathbb{Z}_2 = G_B^R \times \mathbb{Z}_2$, ensuring $w_2(\rho_B^L) = w_2(\rho_B^R) = 0$ and vanishing mixed GSO anomalies.*
4. *For every commuting pair $(f, g) \in \mathrm{Dic}_{24}^2$ ($fg = gf$), there exists a nonzero supercharge $v \in \mathbb{C}^8$ such that $\rho_F(f) v = v$ and $\rho_F(g) v = v$. Consequently, every one of the $216$ commuting torus sectors has vanishing one-loop contribution $\mathcal{Z}[f, g](\tau, \bar{\tau}) = 0$.*
5. *The full group fixes no nonzero supercharge: if $\rho_F(g) v = v$ for all $g \in \mathrm{Dic}_{24}$, then $v = 0$. Moreover, no massless gravitino survives in any nontrivial twisted sector $g \in \mathrm{Dic}_{24} \setminus \{1\}$.*

**Proof.**
Statements 1 and 2 follow from the generator relations $\rho_F^L(r)^4 = I_4$, $\rho_F^R(r)^3 = I_4$, $\rho_F^{L/R}(s)^2 = \rho_F^{L/R}(r)^6$, $\rho_F^{L/R}(s)\rho_F^{L/R}(r) = \rho_F^{L/R}(r)^{11}\rho_F^{L/R}(s)$, unitarity, unit determinants, and direct evaluation of $\frac{1}{2}((\mathrm{Tr}\,U)^2 - \mathrm{Tr}(U^2)) = \mathrm{Tr}(\Lambda^2 U)$. For Statement 3, $\rho_F^L(r^a)_{0,0} = 1 \neq -1$ and $\rho_F^L(r^a s)_{2,2} = 0 \neq -1$; similarly $\rho_F^R(r^a)_{0,0} = \omega^a \neq -1$ (since $(-1)^3 = -1 \neq 1 = (\omega^a)^3$) and $\rho_F^R(r^a s)_{0,0} = 0 \neq -1$.

For Statement 4, let $f g = g f$ in $\mathrm{Dic}_{24}$.
- If $f, g \in \langle r \rangle$ ($f = r^{a_1}, g = r^{a_2}$), both fix the first left-moving supercharge $e_0 = (1, 0, 0, 0;\; 0, 0, 0, 0)^T \in \mathbb{C}^8$.
- Otherwise at least one element, say $f = r^a s$, lies outside $\langle r \rangle$. Direct group calculation shows that the centralizer of $r^a s$ in $\mathrm{Dic}_{24}$ is the order-4 cyclic subgroup $\mathcal{C}_{\mathrm{Dic}_{24}}(r^a s) = \langle r^a s \rangle = \{1,\, r^6,\, r^a s,\, r^{(a+6)\bmod 12} s\}$. On right movers, $\rho_F^R(r^6) = (\rho_F^R(r)^3)^2 = I_4$, and $\rho_F^R(r^a s)$ maps $(\omega^a, 1, 0, 0)^T$ to $(\omega^a \cdot 1,\, \omega^{2a} \cdot \omega^a,\, 0,\, 0)^T = (\omega^a, 1, 0, 0)^T$ because $\omega^{3a} = 1$ (and identically for $r^{(a+6)\bmod 12} s$ since $\omega^6 = 1$). Hence $v_a = (0, 0, 0, 0;\; \omega^a, 1, 0, 0)^T \neq 0$ is fixed by both $f$ and $g$. By Riemann's quartic theta identity (Larotonda, Montero, and Tartaglia, `arXiv:2602.07113`, Appendix B), preservation of a common supercharge (and absence of $-I_4$ in $\mathrm{im}\,\rho_F^{L/R}$) implies $\mathcal{Z}[f, g](\tau, \bar{\tau}) = 0$ identically.

For Statement 5, if $\rho_F(r) v = v$, the diagonal eigenvalues $(1, 1, i, -i \mid \omega, \omega^2, \omega, \omega^2)$ of $\rho_F(r)$ force $v_2 = v_3 = v_4 = v_5 = v_6 = v_7 = 0$; then $\rho_F(s) v = v$ gives $-v_0 = v_0$ and $-v_1 = v_1$, forcing $v_0 = v_1 = 0$. In a nontrivial $g$-twisted sector ($g \neq 1$):
- If $\Pi(g) \neq (0, 0)$, the $I\!I_{1,1}$ shift $V(g) \notin I_{\theta(g)}^* \cap \Gamma^{6,6}$ gives strictly positive internal conformal weight on $S^1$: $\min_{(m,w)\in\mathbb{Z}^2} \frac{1}{2}[(p_L + v_L)^2 + (p_R + v_R)^2] \ge \frac{1}{8} > 0$, lifting all states in the $g$-twisted sector.
- If $\Pi(g) = (0, 0)$ and $g \neq 1$, then $g \in \{r^2, r^4, r^6, r^8, r^{10}\}$. For $g \in \{r^2, r^{10}\}$, both $\theta_L(g) \neq I_6$ and $\theta_R(g) \neq I_6$, so no massless spacetime vector exists on either mover. For $g \in \{r^4, r^8\}$, $\theta_L(g) = I_6$, but $r \in \mathcal{C}_{\mathrm{Dic}_{24}}(g)$ has $\theta_L(r) \neq I_6$ (and acts nontrivially on left fermions/bosons), projecting out the candidate gravitino. For $g = r^6$, $\theta_R(r^6) = I_6$, and $r^6$ is central while $\theta_R(s) \neq I_6$, projecting out the candidate gravitino. $\square$

---

## 5. Cyclic Level Matching, Cyclic Anomaly Triviality, and Non-Vanishing Pure-$G$ Anomaly

### Theorem 4 (Ordinary Cyclic Level Matching and Cyclic Anomaly Cancellation — `PC8320.elemOrd_exact`, `PC8320.cyclic_level_matching`, `PC8320.Phi3_is_3cocycle`, `PC8320.Phi3_cyclic_coboundary`)
1. *For every $g \in \mathrm{Dic}_{24}$ of order $N = \mathrm{ord}(g)$, the spin-compatible twist vectors $\vec{\theta}^L(g), \vec{\theta}^R(g)$ and shift vector $V(g) = (v_L(g), v_R(g))$ satisfy ordinary cyclic level matching:*
   $$\sum_{j=1}^3 \{\theta_j^R(g)\} - \sum_{j=1}^3 \{\theta_j^L(g)\} + (v_R^*(g))^2 - (v_L^*(g))^2 \in \frac{2\mathbb{Z}}{N}.$$
2. *In the decoupled $I\!I_{1,1}$ basis $\{e_m, e_w\}$ with Frenkel–Kac bilinear form $B_{I\!I_{1,1}} = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ ($B_{I\!I_{1,1}} + B_{I\!I_{1,1}}^T = U$), the exact bosonic shift anomaly 3-cocycle on $\mathrm{Dic}_{24}$ is*
   $$\Phi_3(g_1, g_2, g_3) = V(g_1)^T B_{I\!I_{1,1}}\bigl(V(g_2) + V(g_3) - V(g_2 g_3)\bigr) = \frac{1}{2}\,\Pi_1(g_1)\,\Pi_2(g_2)\,\Pi_2(g_3) \in \left\{0, \frac{1}{2}\right\}.$$
   *$\Phi_3$ satisfies the group 3-cocycle identity $\delta \Phi_3 \equiv 0 \pmod{\mathbb{Z}}$ on $\mathrm{Dic}_{24}^4$, and for every $g \in \mathrm{Dic}_{24}$, its restriction to $\langle g \rangle \cong \mathbb{Z}_N$ equals the coboundary $\delta \beta_g \pmod{\mathbb{Z}}$ of the explicit $N$-periodic 2-cochain*
   $$\beta_g(x, y) = \begin{cases}
   \dfrac{(x \bmod 2)(y \bmod 4)}{4}, & \Pi(g) = (1, 1), \\[6pt]
   0, & \Pi(g) \neq (1, 1).
   \end{cases}$$

**Proof.**
Because $\theta_L(g)$ and $\theta_R(g)$ act as $+1$ on $S^1$, $v_{L/R}^*(g) = v_{L/R}(g)$, and $(v_R(g))^2 - (v_L(g))^2 = \frac{1}{4}(2V(g))^T G_{12}(2V(g)) = \frac{1}{2}\Pi_1(g)\Pi_2(g)$.
- When $b = 0$ ($g = r^a$), $\Pi_2(g) = 0$, so $(v_R)^2 - (v_L)^2 = 0$, and spin-lift compatibility $N \sum \{\theta_j^{L/R}\} \in 2\mathbb{Z}$ gives $\sum \{\theta_j^R\} - \sum \{\theta_j^L\} \in \frac{2\mathbb{Z}}{N}$.
- When $b = 1$ ($g = r^a s$), $g^2 = r^6$ has order $2$, so every element $g = r^a s$ has order $N = 4$ in $\mathrm{Dic}_{24}$. Here $\sum \{\theta_j^L(g)\} = 0 + \frac{1}{2} + \frac{1}{2} = 1$, $\sum \{\theta_j^R(g)\} = 0 + \frac{1}{2} + \frac{1}{2} = 1$ (from two $\pi$-rotated $(-1,-1)$ planes), and $(v_R(g))^2 - (v_L(g))^2 = \frac{1}{2}(a \bmod 2) \in \{0, \frac{1}{2}\}$. In both parities of $a$, $1 - 1 + \frac{1}{2}(a \bmod 2) = \frac{1}{2}(a \bmod 2) \in \{0, \frac{1}{2}\} \subset \frac{2\mathbb{Z}}{4}$.

For Statement 2, for $u, v \in \{0, 1\}$, $\frac{u}{2} + \frac{v}{2} - \frac{(u+v)\bmod 2}{2} = u v$, so $V(g_2) + V(g_3) - V(g_2 g_3) = (\Pi_1(g_2)\Pi_1(g_3)) e_m + (\Pi_2(g_2)\Pi_2(g_3)) e_w$, and contracting with $V(g_1)^T B_{I\!I_{1,1}} = (0,\; \frac{1}{2}\Pi_1(g_1))$ yields $\Phi_3(g_1, g_2, g_3) = \frac{1}{2}\Pi_1(g_1)\Pi_2(g_2)\Pi_2(g_3)$. Because $B_{I\!I_{1,1}}$ has integer entries, $\delta \Phi_3(g_1, g_2, g_3, g_4) = \Lambda(g_1, g_2)^T B_{I\!I_{1,1}} \Lambda(g_3, g_4) \in \mathbb{Z}$. On a cyclic subgroup $\langle g \rangle$: if $\Pi(g) \neq (1, 1)$, either $\Pi_1(g^x) = 0$ for all $x$ or $\Pi_2(g^x) = 0$ for all $x$, so $\Phi_3(g^x, g^y, g^z) = 0$ identically; if $\Pi(g) = (1, 1)$, then $N = \mathrm{ord}(g) = 4$, $\Pi(g^x) = (x \bmod 2, x \bmod 2)$, and $\beta_g(x, y) = \frac{1}{4}(x \bmod 2)(y \bmod 4)$ is $4$-periodic in both arguments and satisfies
$$\beta_g(y, z) - \beta_g(x+y, z) + \beta_g(x, y+z) - \beta_g(x, y) \equiv \frac{1}{4}\bigl(2(x\bmod 2)(y\bmod 2)\bigr)(z\bmod 4) \equiv \frac{1}{2}(x\bmod 2)(y\bmod 2)(z\bmod 2) \pmod{1}.$$
Together with Theorem 1 on the decoupled $T^5 \oplus \mathrm{RNS}$ factor, the full worldsheet anomaly vanishes on $\Omega_3^{\mathrm{Spin}}(B\langle g \rangle)$ for every $g \in \mathrm{Dic}_{24}$. $\square$

### Theorem 5 (Non-Vanishing Pure-$G$ Spin-Bordism and Genus-2 Modular Anomaly — `PC8320.Phi3_nontrivial_in_H3`, `PC8320.genus2_mapping_class_anomaly`, `PC8320.pc8320_counterexample_main`)
1. *Let $q_A = r^3$, $q_B = r^6 s$, and $q_C = r^9 s$ in $Q_8 \le \mathrm{Dic}_{24}$, which satisfy the cyclic quaternion relations $q_A q_B = q_C$, $q_B q_C = q_A$, and $q_C q_A = q_B$. In the normalized bar complex $C_*(\mathrm{Dic}_{24}; \mathbb{Z})$, the integer 3-chain*
   $$z_{Q_8} := (q_A, q_B, q_C) + (q_B, q_C, q_A) + (q_C, q_A, q_B)$$
   *is a closed 3-cycle ($\partial_3 z_{Q_8} = 0$) representing an odd generator of $H_3(Q_8; \mathbb{Z}) \cong \mathbb{Z}_8$ inside $H_3(\mathrm{Dic}_{24}; \mathbb{Z}) \cong \mathbb{Z}_{24}$ (an odd multiple of the fundamental class of $X_{Q_8} = S^3 / Q_8 \in \Omega_3^{\mathrm{Spin}}(B\mathrm{Dic}_{24})$).*
2. *Evaluating $\Phi_3$ on $z_{Q_8}$ yields*
   $$\langle \Phi_3, z_{Q_8} \rangle = \Phi_3(q_A, q_B, q_C) + \Phi_3(q_B, q_C, q_A) + \Phi_3(q_C, q_A, q_B) = \frac{1}{2} + 0 + 0 = \frac{1}{2} \notin \mathbb{Z}.$$
   *Consequently, $[\Phi_3] \neq 0$ is a nontrivial cohomology class of order $2$ in $H^3(\mathrm{Dic}_{24}; \mathbb{Q}/\mathbb{Z})$, and the total pure-$G$ worldsheet anomaly phase on $X_{Q_8} = S^3 / Q_8 \in \Omega_3^{\mathrm{Spin}}(B\mathrm{Dic}_{24})$ equals*
   $$\exp\bigl(2\pi i\,\mathcal{A}[X_{Q_8}]\bigr) = \exp\!\left(2\pi i \cdot \frac{1}{2}\right) = -1 \neq +1.$$
3. *Directly on a genus-2 worldsheet $\Sigma_2$, the flat $\mathrm{Dic}_{24}$-bundle with holonomies $(A_1, B_1; A_2, B_2) = (r^3, 1; s, 1)$ satisfies $[r^3, 1][s, 1] = 1$ and is fixed on the nose by the explicit mapping class $\varphi_{\mathrm{cT}}^2 \in \mathrm{Mod}(\Sigma_2)$ (`PC8320.phiCT`) with symplectic period-matrix action*
   $$M_{\mathrm{cT}}^2 = \begin{pmatrix} 1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \\ 0 & 2 & 1 & 0 \\ 2 & 0 & 0 & 1 \end{pmatrix} \in Sp(4, \mathbb{Z}), \qquad \Omega \longmapsto \Omega + \begin{pmatrix} 0 & 2 \\ 2 & 0 \end{pmatrix}$$
   *(acting on the homology column vector $(A_1, A_2, B_1, B_2)^T$ as $A' = A,\; B' = B + S A$ with $S = \bigl(\begin{smallmatrix} 0 & 2 \\ 2 & 0 \end{smallmatrix}\bigr)$, inducing $\Omega \mapsto \Omega + S$ with trivial oscillator determinant factor $\det(I_2) = 1$).*
   *Under $\Omega \mapsto \Omega + \begin{pmatrix} 0 & 2 \\ 2 & 0 \end{pmatrix}$, every term $(m_1, w_1; m_2, w_2) = (n_1 + \frac{1}{2}, k_1;\; n_2, k_2 + \frac{1}{2})$ ($n_1, k_1, n_2, k_2 \in \mathbb{Z}$) of the $I\!I_{1,1}$ genus-2 Narain partition function acquires the anomalous phase*
   $$\exp\!\Bigl(-4\pi i\bigl[(n_1 + \tfrac{1}{2})(k_2 + \tfrac{1}{2}) + k_1 n_2\bigr]\Bigr) = \exp\!\Bigl(2\pi i\bigl[-(2n_1 k_2 + 2k_1 n_2 + n_1 + k_2) - \tfrac{1}{2}\bigr]\Bigr) = -1.$$

**Proof.**
For Statement 1, using $q_A q_B = q_C$, $q_B q_C = q_A$, and $q_C q_A = q_B$, the bar boundary operator $\partial_3(g, h, l) = (h, l) - (gh, l) + (g, hl) - (g, h)$ yields
$$\begin{aligned}
\partial_3 z_{Q_8} &= \bigl[(q_B, q_C) - (q_C, q_C) + (q_A, q_A) - (q_A, q_B)\bigr] \\
&\quad + \bigl[(q_C, q_A) - (q_A, q_A) + (q_B, q_B) - (q_B, q_C)\bigr] \\
&\quad + \bigl[(q_A, q_B) - (q_B, q_B) + (q_C, q_C) - (q_C, q_A)\bigr] = 0.
\end{aligned}$$
For Statement 2, $\Pi(q_A) = \Pi(r^3) = (1, 0)$, $\Pi(q_B) = \Pi(r^6 s) = (0, 1)$, and $\Pi(q_C) = \Pi(r^9 s) = (1, 1)$, giving $\Phi_3(q_A, q_B, q_C) = \frac{1}{2}(1 \cdot 1 \cdot 1) = \frac{1}{2}$, $\Phi_3(q_B, q_C, q_A) = \frac{1}{2}(0 \cdot 1 \cdot 0) = 0$, and $\Phi_3(q_C, q_A, q_B) = \frac{1}{2}(1 \cdot 0 \cdot 1) = 0$. If any 2-cochain $\beta : \mathrm{Dic}_{24}^2 \to \mathbb{Q}$ satisfied $\delta \beta - \Phi_3 \in \mathbb{Z}$, summing over the three cyclic permutations in $z_{Q_8}$ would telescope the $\beta$ terms to $0$ and force $-\frac{1}{2} \in \mathbb{Z}$, a contradiction. Because $H_3(Q_8; \mathbb{Z}) \cong \mathbb{Z}_8$ is generated by the fundamental class $[X_{Q_8}]$ of $X_{Q_8} = S^3 / Q_8$ (which injects into $\Omega_3^{\mathrm{Spin}}(B\mathrm{Dic}_{24}) \cong \mathbb{Z}_{24} \oplus \mathbb{Z}_4 \oplus \mathbb{Z}_4$ and surjects onto $H_3(Q_8; \mathbb{Z})$ under $\Omega_3^{\mathrm{Spin}}(BQ_8) \to \Omega_3^{\mathrm{SO}}(BQ_8)$), any class $[z_{Q_8}] \in H_3(Q_8; \mathbb{Z})$ pairing to $\frac{1}{2} \pmod{1}$ with the order-2 class $[\Phi_3|_{Q_8}] \in H^3(Q_8; \mathbb{Q}/\mathbb{Z})$ is an odd multiple $(2t + 1)[X_{Q_8}]$, forcing $\langle \Phi_3, [X_{Q_8}] \rangle \equiv \frac{1}{2} \pmod{1}$. Adding the pure-twist $T^5 \oplus \mathrm{RNS}$ contribution from Theorem 1 ($\equiv 0 \pmod{1}$) yields total anomaly $\mathcal{A}[X_{Q_8}] \equiv \frac{1}{2} \pmod{1}$, i.e. phase $-1 \neq +1$.

Statement 3 follows by direct evaluation of the Lickorish Dehn-twist composition $\varphi_{\mathrm{cT}}$ on $(r^3, 1, s, 1)$ ($\varphi_{\mathrm{cT}}(r^3, 1, s, 1) = (r^3, r^6 s, r^6 s, r^3)$ and $\varphi_{\mathrm{cT}}^2(r^3, 1, s, 1) = (r^3, 1, s, 1)$) and expanding $-2[(n_1 + \frac{1}{2})(k_2 + \frac{1}{2}) + k_1 n_2] = -(2n_1 k_2 + 2k_1 n_2 + n_1 + k_2) - \frac{1}{2}$. $\square$

---

## 6. Theorem-to-Code Correspondence

All finite-group, Narain-lattice, unitary-representation, supercharge-preservation, supersymmetry-breaking, cyclic level-matching, group-cohomology ($H^3(\mathrm{Dic}_{24}; \mathbb{Q}/\mathbb{Z})$), and genus-2 mapping-class statements in Theorems 1–5 are formalized end-to-end in Lean 4.35.0 (`lean/PC8320.lean`, zero `sorry`, zero `native_decide`) and verified independently in `verify_pc8320.py`. The differential-topological identifications connecting the 3D Atiyah–Patodi–Singer reduced $\eta$-invariant to $\Omega_3^{\mathrm{Spin}}(BSU(4)) = 0$ (Theorem 1(2)) and identifying the fundamental class $[X_{Q_8}] \in \Omega_3^{\mathrm{Spin}}(B\mathrm{Dic}_{24})$ with the odd generator $[z_{Q_8}] \in H_3(Q_8; \mathbb{Z})$ of the Frenkel–Kac shift anomaly (Theorem 5(1)–(2)) are proved analytically above and cross-checked against Gilkey's spherical-space-form formula and the explicit genus-2 Siegel–Narain partition function.

| Mathematical Claim | Lean 4.35.0 Declaration (`lean/PC8320.lean`) | Pure-Stdlib Verifier (`verify_pc8320.py`) |
| :--- | :--- | :--- |
| Rank-4 $SU(4) \to SO(6)$ Chern-root identity & Gilkey reduced-$\eta$ cancellation on $X_{Q_8}$ | `PC8320.pure_twist_chern_identity`, `PC8320.pure_twist_gilkey_cancellation_Q8` | `verify_suite_1_pure_twist` |
| $\mathrm{Dic}_{24}$ group laws, $I\!I_{6,6}$ unimodular lattice isometry, and space-group homomorphism | `PC8320.dic24_presentation_and_nonabelian`, `PC8320.G12_even_unimodular_isometric_II66`, `PC8320.latAct_mul`, `PC8320.latAct_preserves_G12`, `PC8320.space_group_hom_mod2` | `verify_suite_2_group_and_lattice` |
| Faithful $SU(4)_L \times SU(4)_R$ supercharges, spin-lift splitting, 216/216 torus cancellation, and SUSY breaking | `PC8320.rho_in_SU4`, `PC8320.rhoF_injective`, `PC8320.spin_lift_no_minus_id`, `PC8320.spin_lift_boson_trace_compat`, `PC8320.commuting_pair_common_supercharge`, `PC8320.no_global_supercharge`, `PC8320.no_twisted_gravitino` | `verify_suite_3_supercharges_and_susy` |
| Ordinary cyclic level matching and cyclic 3-cocycle coboundary trivialization | `PC8320.elemOrd_exact`, `PC8320.cyclic_level_matching`, `PC8320.Phi3_is_3cocycle`, `PC8320.Phi3_cyclic_coboundary` | `verify_suite_4_cyclic_tests` |
| Bar-cycle closure $\partial_3 z_{Q_8} = 0$, order-2 class $[\Phi_3] \neq 0 \in H^3(\mathrm{Dic}_{24}; \mathbb{Q}/\mathbb{Z})$ with value $\frac{1}{2}$ on $z_{Q_8}$, genus-2 mapping-class anomaly, and main counterexample theorem | `PC8320.Phi3_nontrivial_in_H3`, `PC8320.genus2_mapping_class_anomaly`, `PC8320.pc8320_counterexample_main` | `verify_suite_5_nontrivial_anomaly`, `verify_suite_6_negative_tamper_controls` |

---

## 7. Key References

1. B. Fraiman, V. Larotonda, and M. Tartaglia, "Non-abelian asymmetric orbifolds with vanishing one-loop vacuum energy," `arXiv:2607.15349` [hep-th] (2026).
2. V. Larotonda, M. Montero, and M. Tartaglia, "Asymmetric orbifolds with vanishing one-loop vacuum energy," `arXiv:2602.07113` [hep-th] (2026).
3. M. Tartaglia, "Modular invariance and Dai-Freed anomalies of Type II asymmetric orbifolds," `arXiv:2612.19257` [hep-th] (2026).
4. T. Johnson-Freyd, "Supersymmetry and the Suzuki chain," *Tunis. J. Math.* **3** (2021), 309–359.
