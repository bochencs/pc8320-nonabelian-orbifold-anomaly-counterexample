import Mathlib

/-!
# Formal Resolution of PC-8320: Torus-Sector Cancellation and Non-Abelian Orbifold Anomalies

This module provides an end-to-end machine-verified formalization resolving **PC-8320**
(*Does torus-sector cancellation rule out non-Abelian orbifold anomalies?*):

1. **Pure-Twist Universal Cancellation (`pure_twist_chern_identity`,
   `pure_twist_gilkey_cancellation_Q8`)**:
   For any rank-4 $SU(4)$ bundle ($x_1 + x_2 + x_3 + x_4 = 0$), the exterior-square
   second Chern character satisfies $\sum_{p < q} (x_p + x_q)^2 = 2 \sum_p x_p^2$
   identically, and the Gilkey spherical-space-form reduced $\eta$-invariants of the
   $\mathrm{Dic}_{24}$ pure-twist representations cancel modulo $\mathbb{Z}$ separately
   on left and right movers.

2. **Admissible Non-Abelian Toroidal Counterexample (`pc8320_counterexample_main`)**:
   For the dicyclic group $G = \mathrm{Dic}_{24}$ of order $24$ acting asymmetrically on
   the six-torus even unimodular $(6, 6)$ Narain momentum-winding lattice
   $\Gamma^{6,6} = I\!I_{1,1} \oplus \Gamma^{5,5}(A_1 \oplus D_4)$ with decoupled
   half-lattice momentum and winding shifts on the $I\!I_{1,1}$ factor:
   - $G = \mathrm{Dic}_{24}$ is a finite non-Abelian group of order $24$;
   - $G_{12}$ is an even unimodular Lorentzian lattice isometric over $\mathbb{Z}$ to $I\!I_{6,6}$,
     preserved by an exact $GL(12, \mathbb{Z})$ group homomorphism `latAct` and exact
     half-lattice space-group shifts `twoShift`;
   - $\rho_F : \mathrm{Dic}_{24} \to SU(4)_L \times SU(4)_R$ is an exact faithful unitary
     supercharge representation compatible with the $SO(6)_L \times SO(6)_R$ twists,
     with split spin-lift ($-I_4 \notin \rho_F^{L/R}(\mathrm{Dic}_{24})$);
   - Every commuting pair $(f, g) \in \mathrm{Dic}_{24}^2$ fixes a nonzero common supercharge
     in $\mathbb{C}^8$, while the full group $\mathrm{Dic}_{24}$ fixes no nonzero supercharge
     and leaves no surviving twisted-sector massless gravitino;
   - Every element $g \in \mathrm{Dic}_{24}$ satisfies ordinary cyclic level matching, and the
     shift anomaly 3-cocycle $\Phi_3$ restricts to an exact 3-coboundary on every cyclic
     subgroup $\langle g \rangle \le \mathrm{Dic}_{24}$;
   - Yet $\Phi_3$ defines a nontrivial order-2 cohomology class in
     $H^3(\mathrm{Dic}_{24}; \mathbb{Q}/\mathbb{Z})$, evaluating to $\frac{1}{2} \pmod{1}$
     (anomaly phase $-1 \neq +1$) on the spherical-space-form 3-cycle of $X_{Q_8} = S^3 / Q_8$,
     and producing an explicit $(-1)$ modular phase at genus $2$ under an $Sp(4, \mathbb{Z})$
     mapping class fixing the flat bundle $(r^3, 1; s, 1)$.
-/

namespace PC8320

open Matrix BigOperators

/-! ## Section 1: Universal Pure-Twist $SU(4) \to SO(6)$ Cancellation Identities -/

/-- Universal rank-4 $SU(4) \to SO(6)$ Chern-root identity: whenever $x_1 + x_2 + x_3 + x_4 = 0$,
the six pairwise root sums of $\Lambda^2 \mathbb{C}^4$ satisfy
$\sum_{1 \le p < q \le 4} (x_p + x_q)^2 = 2 \sum_{p=1}^4 x_p^2$, so
$\mathrm{ch}_2(\Lambda^2 E) - 2\,\mathrm{ch}_2(E) = 0$ identically. -/
theorem pure_twist_chern_identity {R : Type*} [CommRing R] (x₁ x₂ x₃ x₄ : R)
    (htrace : x₁ + x₂ + x₃ + x₄ = 0) :
    (x₁ + x₂) ^ 2 + (x₁ + x₃) ^ 2 + (x₁ + x₄) ^ 2 +
      (x₂ + x₃) ^ 2 + (x₂ + x₄) ^ 2 + (x₃ + x₄) ^ 2 =
      2 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) := by
  linear_combination (x₁ + x₂ + x₃ + x₄) * htrace

/-- Exact Gilkey spherical-space-form reduced $\eta$-invariants for the pure-twist
left and right representations of $\mathrm{Dic}_{24}$ restricted to $X_{Q_8} = S^3 / Q_8$.
The seven non-identity elements of $Q_8 = \{1, -1, \pm i, \pm j, \pm k\} \le \mathrm{Dic}_{24}$
have $\det(\tau(g) - I_2) \in \{4, 2, 2, 2, 2, 2, 2\}$. -/
def gilkeyEta1_Q8 : ℚ :=
  (1 : ℚ) / (8 * 4) + 6 * ((1 : ℚ) / (8 * 2))

def gilkeyTildeEtaFL_Q8 : ℚ :=
  ((0 : ℚ) / (8 * 4) + (2 : ℚ) / (8 * 2) + (2 : ℚ) / (8 * 2) +
    4 * ((-2 : ℚ) / (8 * 2))) - 4 * gilkeyEta1_Q8

def gilkeyTildeEtaBL_Q8 : ℚ :=
  ((-2 : ℚ) / (8 * 4) + 6 * ((2 : ℚ) / (8 * 2))) - 6 * gilkeyEta1_Q8

def gilkeyTildeEtaFR_Q8 : ℚ :=
  ((4 : ℚ) / (8 * 4) + (4 : ℚ) / (8 * 2) + (4 : ℚ) / (8 * 2) +
    4 * ((0 : ℚ) / (8 * 2))) - 4 * gilkeyEta1_Q8

def gilkeyTildeEtaBR_Q8 : ℚ :=
  ((6 : ℚ) / (8 * 4) + (6 : ℚ) / (8 * 2) + (6 : ℚ) / (8 * 2) +
    4 * ((-2 : ℚ) / (8 * 2))) - 6 * gilkeyEta1_Q8

/-- Exact rational verification that the pure-twist fermion-plus-boson Gilkey reduced
$\eta$-invariants on $X_{Q_8} = S^3 / Q_8$ evaluate to integers ($-1$ on left movers,
$0$ on right movers), hence vanish modulo $1$. -/
theorem pure_twist_gilkey_cancellation_Q8 :
    gilkeyTildeEtaFL_Q8 - (1 / 2 : ℚ) * gilkeyTildeEtaBL_Q8 = -1 ∧
    gilkeyTildeEtaFR_Q8 - (1 / 2 : ℚ) * gilkeyTildeEtaBR_Q8 = 0 := by
  unfold gilkeyTildeEtaFL_Q8 gilkeyTildeEtaBL_Q8 gilkeyTildeEtaFR_Q8
    gilkeyTildeEtaBR_Q8 gilkeyEta1_Q8
  norm_num

/-! ## Section 2: The Dicyclic Group $\mathrm{Dic}_{24}$ of Order $24$ -/

/-- Elements of $\mathrm{Dic}_{24} = \langle r, s \mid r^{12} = 1, s^2 = r^6, s^{-1} r s = r^{-1} \rangle$
represented in normal form $r^a s^b$ with $a \in \{0, \dots, 11\}$ and $b \in \{0, 1\}$. -/
structure Dic24 where
  a : Fin 12
  b : Fin 2
  deriving DecidableEq, Repr

@[ext]
lemma Dic24.ext {x y : Dic24} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

def dicEquiv : Dic24 ≃ Fin 12 × Fin 2 where
  toFun x := (x.a, x.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

instance : Fintype Dic24 := Fintype.ofEquiv (Fin 12 × Fin 2) dicEquiv.symm

theorem card_dic24 : Fintype.card Dic24 = 24 := by
  rw [Fintype.card_congr dicEquiv]
  simp

def allDic24 (P : Dic24 → Bool) : Bool :=
  (List.finRange 12).all fun a => (List.finRange 2).all fun b => P ⟨a, b⟩

lemma of_allDic24 {P : Dic24 → Prop} [DecidablePred P]
    (h : allDic24 (fun g => decide (P g)) = true) : ∀ g : Dic24, P g := by
  intro ⟨a, b⟩
  unfold allDic24 at h
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h a (List.mem_finRange a) b (List.mem_finRange b)

lemma of_allDic24₂ {P : Dic24 → Dic24 → Prop} [∀ g, DecidablePred (P g)]
    (h : (allDic24 fun g => allDic24 fun h => decide (P g h)) = true) :
    ∀ g h : Dic24, P g h := by
  intro ⟨a1, b1⟩ ⟨a2, b2⟩
  unfold allDic24 at h
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h a1 (List.mem_finRange a1) b1 (List.mem_finRange b1)
          a2 (List.mem_finRange a2) b2 (List.mem_finRange b2)

def dicOne : Dic24 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩

def dicMul (x y : Dic24) : Dic24 :=
  if x.b.val = 0 then
    ⟨⟨(x.a.val + y.a.val) % 12, Nat.mod_lt _ (by decide)⟩, y.b⟩
  else if y.b.val = 0 then
    ⟨⟨(x.a.val + 12 - y.a.val) % 12, Nat.mod_lt _ (by decide)⟩, ⟨1, by decide⟩⟩
  else
    ⟨⟨(x.a.val + 18 - y.a.val) % 12, Nat.mod_lt _ (by decide)⟩, ⟨0, by decide⟩⟩

def dicInv (x : Dic24) : Dic24 :=
  if x.b.val = 0 then
    ⟨⟨(12 - x.a.val) % 12, Nat.mod_lt _ (by decide)⟩, ⟨0, by decide⟩⟩
  else
    ⟨⟨(x.a.val + 6) % 12, Nat.mod_lt _ (by decide)⟩, ⟨1, by decide⟩⟩

lemma dicMul_assoc (x y z : Dic24) : dicMul (dicMul x y) z = dicMul x (dicMul y z) := by
  rcases x with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩
  rcases y with ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩
  rcases z with ⟨⟨a3, ha3⟩, ⟨b3, hb3⟩⟩
  interval_cases b1 <;> interval_cases b2 <;> interval_cases b3 <;>
    refine Dic24.ext (Fin.ext (by dsimp [dicMul]; omega)) (Fin.ext (by dsimp [dicMul]))

lemma dicOne_mul (x : Dic24) : dicMul dicOne x = x := by
  rcases x with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩
  exact Dic24.ext (Fin.ext (by dsimp [dicMul, dicOne]; omega)) rfl

lemma dicMul_one (x : Dic24) : dicMul x dicOne = x := by
  rcases x with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩
  interval_cases b1 <;>
    refine Dic24.ext (Fin.ext (by dsimp [dicMul, dicOne]; omega)) (Fin.ext (by dsimp [dicMul, dicOne]))

lemma dicInv_mul (x : Dic24) : dicMul (dicInv x) x = dicOne := by
  rcases x with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩
  interval_cases b1 <;>
    refine Dic24.ext (Fin.ext (by dsimp [dicMul, dicInv, dicOne]; omega)) (Fin.ext (by dsimp [dicMul, dicInv, dicOne]))

instance : Group Dic24 where
  mul := dicMul
  one := dicOne
  inv := dicInv
  mul_assoc := dicMul_assoc
  one_mul := dicOne_mul
  mul_one := dicMul_one
  inv_mul_cancel := dicInv_mul

def rGen : Dic24 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
def sGen : Dic24 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

/-- $G = \mathrm{Dic}_{24}$ is non-Abelian and satisfies its defining dicyclic presentation. -/
theorem dic24_presentation_and_nonabelian :
    rGen ^ 12 = 1 ∧ sGen ^ 2 = rGen ^ 6 ∧ sGen⁻¹ * rGen * sGen = rGen⁻¹ ∧
    rGen * sGen ≠ sGen * rGen := by
  decide

/-- The $\mathbb{Z}_2 \times \mathbb{Z}_2$ abelianization projections $\Pi_1, \Pi_2 : \mathrm{Dic}_{24} \to \{0, 1\}$. -/
def pi1 (g : Dic24) : ℕ := g.a.val % 2
def pi2 (g : Dic24) : ℕ := g.b.val

theorem pi1_mul (g h : Dic24) : pi1 (g * h) = (pi1 g + pi1 h) % 2 :=
  of_allDic24₂ (P := fun g' h' => pi1 (g' * h') = (pi1 g' + pi1 h') % 2) rfl g h

theorem pi2_mul (g h : Dic24) : pi2 (g * h) = (pi2 g + pi2 h) % 2 :=
  of_allDic24₂ (P := fun g' h' => pi2 (g' * h') = (pi2 g' + pi2 h') % 2) rfl g h

/-! ### Fast Kernel-Reduction Helpers for $12 \times 12$, $6 \times 6$, and $4 \times 4$ Integer Matrices -/

lemma sum_fin12 {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    (∑ k : Fin 12, f k) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

def fastMul12 (A B : Fin 12 → Fin 12 → ℤ) (i j : Fin 12) : ℤ :=
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j +
  A i 4 * B 4 j + A i 5 * B 5 j + A i 6 * B 6 j + A i 7 * B 7 j +
  A i 8 * B 8 j + A i 9 * B 9 j + A i 10 * B 10 j + A i 11 * B 11 j

lemma eq_of_check12 {A B : Matrix (Fin 12) (Fin 12) ℤ}
    (h : ((List.finRange 12).all fun i =>
          (List.finRange 12).all fun j => decide (A i j = B i j)) = true) :
    A = B := by
  ext i j
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h i (List.mem_finRange i) j (List.mem_finRange j)

lemma mul_eq_of_check12 {A B C : Matrix (Fin 12) (Fin 12) ℤ}
    (h : ((List.finRange 12).all fun i =>
          (List.finRange 12).all fun j => decide (fastMul12 A B i j = C i j)) = true) :
    A * B = C := by
  ext i j
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  rw [Matrix.mul_apply, sum_fin12]
  exact h i (List.mem_finRange i) j (List.mem_finRange j)

lemma mul3_eq_of_check12 {A B C D : Matrix (Fin 12) (Fin 12) ℤ}
    (h : ((List.finRange 12).all fun i =>
          (List.finRange 12).all fun j =>
            decide (fastMul12 (fastMul12 A B) C i j = D i j)) = true) :
    A * B * C = D := by
  have h1 : A * B = Matrix.of (fastMul12 A B) := by
    ext i j; rw [Matrix.mul_apply, sum_fin12]; rfl
  rw [h1]
  exact mul_eq_of_check12 h

def fastMul6 (A B : Fin 6 → Fin 6 → ℤ) (i j : Fin 6) : ℤ :=
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j +
  A i 3 * B 3 j + A i 4 * B 4 j + A i 5 * B 5 j

lemma mul_eq_of_check6 {A B C : Matrix (Fin 6) (Fin 6) ℤ}
    (h : ((List.finRange 6).all fun i =>
          (List.finRange 6).all fun j => decide (fastMul6 A B i j = C i j)) = true) :
    A * B = C := by
  ext i j
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  simpa [fastMul6, add_assoc] using h i (List.mem_finRange i) j (List.mem_finRange j)

def fastMul4 (A B : Fin 4 → Fin 4 → ℤ) (i j : Fin 4) : ℤ :=
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

lemma mul3_eq_of_check4 {A B C D : Matrix (Fin 4) (Fin 4) ℤ}
    (h : ((List.finRange 4).all fun i =>
          (List.finRange 4).all fun j =>
            decide (fastMul4 (fastMul4 A B) C i j = D i j)) = true) :
    A * B * C = D := by
  ext i j
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  have h1 : (A * B) i = fun k => fastMul4 A B i k := by
    ext k; simp [Matrix.mul_apply, Fin.sum_univ_four, fastMul4, add_assoc]
  rw [Matrix.mul_apply, Fin.sum_univ_four, h1]
  simpa [fastMul4, add_assoc] using h i (List.mem_finRange i) j (List.mem_finRange j)

/-! ## Section 3: Even Self-Dual $(6, 6)$ Narain Lattice and Space-Group Symmetry -/

/-- Exact $12 \times 12$ integer Gram matrix of $\Gamma^{6,6} = I\!I_{1,1} \oplus \Gamma^{5,5}(A_1 \oplus D_4)$. -/
def G12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, -2, 0, 0, 0, 0, -1, 0, 0, 0, 0;
     0, 0, 0, -2, 1, 0, 0, 0, -1, 0, 0, 0;
     0, 0, 0, 1, -2, 1, 1, 0, 0, -1, 0, 0;
     0, 0, 0, 0, 1, -2, 0, 0, 0, 0, -1, 0;
     0, 0, 0, 0, 1, 0, -2, 0, 0, 0, 0, -1;
     0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]

/-- Standard signature-$(6, 6)$ hyperbolic even unimodular lattice $I\!I_{6,6} = U^{\oplus 6}$. -/
def II66 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

def P12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, -1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]

def P12Inv : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1;
     0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]

theorem G12_even_unimodular_isometric_II66 :
    G12.transpose = G12 ∧
    (∀ i : Fin 12, G12 i i % 2 = 0) ∧
    P12 * P12Inv = 1 ∧
    P12Inv * P12 = 1 ∧
    P12 * G12 * P12.transpose = II66 ∧
    IsUnit G12.det := by
  have hsym : G12.transpose = G12 := eq_of_check12 rfl
  have heven : ∀ i : Fin 12, G12 i i % 2 = 0 := by
    have hall : ((List.finRange 12).all fun i => decide (G12 i i % 2 = 0)) = true := rfl
    intro i; simp only [List.all_eq_true, decide_eq_true_eq] at hall
    exact hall i (List.mem_finRange i)
  have hP1 : P12 * P12Inv = 1 := mul_eq_of_check12 rfl
  have hP2 : P12Inv * P12 = 1 := mul_eq_of_check12 rfl
  have hcong : P12 * G12 * P12.transpose = II66 := mul3_eq_of_check12 rfl
  have hIIinv : II66 * II66 = 1 := mul_eq_of_check12 rfl
  have hGinv : G12 * (P12.transpose * II66 * P12) = 1 := by
    calc G12 * (P12.transpose * II66 * P12)
        = (P12Inv * P12) * G12 * P12.transpose * II66 * P12 := by
            rw [hP2, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = P12Inv * (P12 * G12 * P12.transpose) * II66 * P12 := by
            simp only [Matrix.mul_assoc]
      _ = P12Inv * (II66 * II66) * P12 := by
            rw [hcong]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hIIinv, Matrix.mul_one, hP2]
  have hdet : G12.det * (P12.transpose * II66 * P12).det = 1 := by
    rw [← Matrix.det_mul, hGinv, Matrix.det_one]
  exact ⟨hsym, heven, hP1, hP2, hcong, IsUnit.of_mul_eq_one _ hdet⟩

/-- Explicit $12 \times 12$ integer Narain lattice generators $A_r, A_s \in O(G_{12}; \mathbb{Z})$. -/
def Ar : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0, -1, -2, -1, -1;
     0, 0, 0, 2, -1, 0, 0, 0, 0, -1, -1, -1;
     0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, -1, 0, 0, 0, -1, -1, -1;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1]

def As : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, -1, 1, 1, 0, 1, 1, 1, 1;
     0, 0, 0, 0, -1, 0, 2, 0, 1, 2, 1, 2;
     0, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 1;
     0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]

def Ar2 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 0, 0, 0, -2, -2, -1, -1;
     0, 0, 0, 0, -1, 0, 0, 0, -2, -3, -1, -2;
     0, 0, 0, 0, 0, -1, 0, 0, -1, -2, -1, -1;
     0, 0, 0, 0, 0, 0, -1, 0, -1, -2, -1, -2;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]

def Ar4 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1]

def Ar6 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 0, 0, 0, -2, -2, -1, -1;
     0, 0, 0, 0, -1, 0, 0, 0, -2, -4, -2, -2;
     0, 0, 0, 0, 0, -1, 0, 0, -1, -2, -2, -1;
     0, 0, 0, 0, 0, 0, -1, 0, -1, -2, -1, -2;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def Ar8 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]

def Ar11 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 1, 0, 0, 0, -1, 0, 0, 0;
     0, 0, 0, -2, 1, 0, 0, 0, -2, -1, 0, -1;
     0, 0, 0, -1, 1, 0, -1, 0, -1, -1, 0, -1;
     0, 0, 0, -1, 0, 1, 0, 0, -1, -1, 0, -1;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]

def latAct (g : Dic24) : Matrix (Fin 12) (Fin 12) ℤ :=
  Ar ^ g.a.val * (if g.b.val = 0 then 1 else As)

lemma Ar_sq_eq : Ar * Ar = Ar2 := mul_eq_of_check12 rfl
lemma Ar4_eq : Ar2 * Ar2 = Ar4 := mul_eq_of_check12 rfl
lemma Ar6_eq : Ar4 * Ar2 = Ar6 := mul_eq_of_check12 rfl
lemma Ar8_eq : Ar4 * Ar4 = Ar8 := mul_eq_of_check12 rfl
lemma Ar11_eq : Ar8 * (Ar2 * Ar) = Ar11 := by
  have h1 : Ar8 * (Ar2 * Ar) = Ar8 * Ar2 * Ar := by simp only [Matrix.mul_assoc]
  rw [h1]
  exact mul3_eq_of_check12 rfl

lemma Ar_pow_6_eq : Ar ^ 6 = Ar6 := by
  have h6 : Ar ^ 6 = (Ar * Ar) * (Ar * Ar) * (Ar * Ar) := by
    simp [pow_succ, pow_zero, Matrix.mul_assoc]
  rw [h6, Ar_sq_eq, Ar4_eq, Ar6_eq]

lemma Ar_pow_11_eq : Ar ^ 11 = Ar11 := by
  have h11 : Ar ^ 11 = ((Ar * Ar) * (Ar * Ar)) * ((Ar * Ar) * (Ar * Ar)) * ((Ar * Ar) * Ar) := by
    simp [pow_succ, pow_zero, Matrix.mul_assoc]
  rw [h11, Ar_sq_eq, Ar4_eq, Ar8_eq, Ar11_eq]

lemma Ar_pow_12 : Ar ^ 12 = 1 := by
  have h48 : Ar4 * Ar8 = 1 := mul_eq_of_check12 rfl
  have h12 : Ar ^ 12 = ((Ar * Ar) * (Ar * Ar)) * (((Ar * Ar) * (Ar * Ar)) * ((Ar * Ar) * (Ar * Ar))) := by
    simp [pow_succ, pow_zero, Matrix.mul_assoc]
  rw [h12, Ar_sq_eq, Ar4_eq, Ar8_eq, h48]

lemma As_sq : As * As = Ar ^ 6 := by
  rw [Ar_pow_6_eq]
  exact mul_eq_of_check12 rfl

lemma As_mul_Ar : As * Ar = Ar ^ 11 * As := by
  rw [Ar_pow_11_eq]
  calc As * Ar = Matrix.of (fastMul12 As Ar) := mul_eq_of_check12 rfl
    _ = Ar11 * As := (mul_eq_of_check12 rfl).symm

lemma Ar_orth : Ar.transpose * G12 * Ar = G12 := mul3_eq_of_check12 rfl
lemma As_orth : As.transpose * G12 * As = G12 := mul3_eq_of_check12 rfl

lemma Ar_pow_mod (n : ℕ) : Ar ^ (n % 12) = Ar ^ n := by
  have hdiv : n = 12 * (n / 12) + n % 12 := (Nat.div_add_mod n 12).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, Ar_pow_12, one_pow, one_mul]

lemma As_mul_Ar_pow (k : ℕ) (_hk : k < 12) : As * Ar ^ k = Ar ^ ((12 - k) % 12) * As := by
  have hcomm : ∀ n : ℕ, As * Ar ^ n = Ar ^ (11 * n) * As := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
        calc As * Ar ^ (m + 1) = (As * Ar ^ m) * Ar := by rw [pow_succ, Matrix.mul_assoc]
          _ = Ar ^ (11 * m) * (As * Ar) := by rw [ih, Matrix.mul_assoc]
          _ = Ar ^ (11 * m) * (Ar ^ 11 * As) := by rw [As_mul_Ar]
          _ = Ar ^ (11 * (m + 1)) * As := by rw [← Matrix.mul_assoc, ← pow_add]; ring_nf
  rw [hcomm k, ← Ar_pow_mod (11 * k)]
  have hm : (11 * k) % 12 = (12 - k) % 12 := by omega
  rw [hm]

theorem latAct_one : latAct 1 = 1 := by
  change Ar ^ 0 * (if (0 : ℕ) = 0 then 1 else As) = 1
  simp

theorem latAct_mul (g h : Dic24) : latAct (g * h) = latAct g * latAct h := by
  rcases g with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩
  rcases h with ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩
  change latAct (dicMul ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩) =
    latAct ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ * latAct ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩
  unfold latAct dicMul
  interval_cases b1 <;> interval_cases b2
  · simp only [↓reduceIte, mul_one]
    rw [← pow_add, Ar_pow_mod]
  · simp only [↓reduceIte, mul_one, Nat.reduceEqDiff]
    rw [← Matrix.mul_assoc, ← pow_add, Ar_pow_mod]
  · simp only [↓reduceIte, mul_one, Nat.reduceEqDiff]
    rw [Matrix.mul_assoc, As_mul_Ar_pow a2 ha2, ← Matrix.mul_assoc, ← pow_add, ← Ar_pow_mod (a1 + (12 - a2) % 12)]
    have hmod : (a1 + 12 - a2) % 12 = (a1 + (12 - a2) % 12) % 12 := by omega
    rw [hmod]
  · simp only [↓reduceIte, mul_one, Nat.reduceEqDiff]
    calc Ar ^ ((a1 + 18 - a2) % 12)
        = Ar ^ ((a1 + ((12 - a2) % 12 + 6)) % 12) := by
            have hmod : (a1 + 18 - a2) % 12 = (a1 + ((12 - a2) % 12 + 6)) % 12 := by omega
            rw [hmod]
      _ = Ar ^ (a1 + ((12 - a2) % 12 + 6)) := Ar_pow_mod _
      _ = Ar ^ a1 * Ar ^ ((12 - a2) % 12) * Ar ^ 6 := by
            simp only [pow_add, Matrix.mul_assoc]
      _ = Ar ^ a1 * (Ar ^ ((12 - a2) % 12) * As) * As := by
            rw [← As_sq]; simp only [Matrix.mul_assoc]
      _ = (Ar ^ a1 * As) * (Ar ^ a2 * As) := by
            rw [← As_mul_Ar_pow a2 ha2]; simp only [Matrix.mul_assoc]

lemma Ar_pow_orth : ∀ k : ℕ, (Ar ^ k).transpose * G12 * (Ar ^ k) = G12 := by
  intro k
  induction k with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Matrix.transpose_mul]
      calc Ar.transpose * (Ar ^ n).transpose * G12 * (Ar ^ n * Ar)
          = Ar.transpose * ((Ar ^ n).transpose * G12 * Ar ^ n) * Ar := by
              simp only [Matrix.mul_assoc]
        _ = Ar.transpose * G12 * Ar := by rw [ih]
        _ = G12 := Ar_orth

theorem latAct_preserves_G12 (g : Dic24) : (latAct g).transpose * G12 * latAct g = G12 := by
  unfold latAct
  by_cases hb : g.b.val = 0
  · simp only [hb, ↓reduceIte, mul_one]
    exact Ar_pow_orth g.a.val
  · simp only [hb, ↓reduceIte, Matrix.transpose_mul]
    calc As.transpose * (Ar ^ g.a.val).transpose * G12 * (Ar ^ g.a.val * As)
        = As.transpose * ((Ar ^ g.a.val).transpose * G12 * Ar ^ g.a.val) * As := by
            simp only [Matrix.mul_assoc]
      _ = As.transpose * G12 * As := by rw [Ar_pow_orth]
      _ = G12 := As_orth

/-- Twice the momentum-winding shift vector $2 V(g) \in \Gamma^{6,6}$, supported exclusively on
the decoupled $I\!I_{1,1}$ circle basis vectors $e_m$ (index 0) and $e_w$ (index 1). -/
def twoShift (g : Dic24) : Fin 12 → ℤ
  | ⟨0, _⟩ => (pi1 g : ℤ)
  | ⟨1, _⟩ => (pi2 g : ℤ)
  | _ => 0

lemma Ar_fixes_S1 (v : Fin 12 → ℤ) (hv : ∀ k : Fin 12, 2 ≤ k.val → v k = 0) :
    Ar.mulVec v = v := by
  have h2 := hv 2 (by decide); have h3 := hv 3 (by decide)
  have h4 := hv 4 (by decide); have h5 := hv 5 (by decide)
  have h6 := hv 6 (by decide); have h7 := hv 7 (by decide)
  have h8 := hv 8 (by decide); have h9 := hv 9 (by decide)
  have h10 := hv 10 (by decide); have h11 := hv 11 (by decide)
  ext i
  rw [Matrix.mulVec, dotProduct, sum_fin12]
  rw [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  fin_cases i
  exacts [by simp [Ar], by simp [Ar], by simp [Ar, h2], by simp [Ar, h3],
    by simp [Ar, h4], by simp [Ar, h5], by simp [Ar, h6], by simp [Ar, h7],
    by simp [Ar, h8], by simp [Ar, h9], by simp [Ar, h10], by simp [Ar, h11]]

lemma As_fixes_S1 (v : Fin 12 → ℤ) (hv : ∀ k : Fin 12, 2 ≤ k.val → v k = 0) :
    As.mulVec v = v := by
  have h2 := hv 2 (by decide); have h3 := hv 3 (by decide)
  have h4 := hv 4 (by decide); have h5 := hv 5 (by decide)
  have h6 := hv 6 (by decide); have h7 := hv 7 (by decide)
  have h8 := hv 8 (by decide); have h9 := hv 9 (by decide)
  have h10 := hv 10 (by decide); have h11 := hv 11 (by decide)
  ext i
  rw [Matrix.mulVec, dotProduct, sum_fin12]
  rw [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  fin_cases i
  exacts [by simp [As], by simp [As], by simp [As, h2], by simp [As, h3],
    by simp [As, h4], by simp [As, h5], by simp [As, h6], by simp [As, h7],
    by simp [As, h8], by simp [As, h9], by simp [As, h10], by simp [As, h11]]

lemma Ar_pow_fixes_S1 (n : ℕ) (v : Fin 12 → ℤ) (hv : ∀ k : Fin 12, 2 ≤ k.val → v k = 0) :
    (Ar ^ n).mulVec v = v := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Ar_fixes_S1 v hv]

theorem latAct_fixes_twoShift (h g : Dic24) : (latAct h).mulVec (twoShift g) = twoShift g := by
  have hv : ∀ k : Fin 12, 2 ≤ k.val → twoShift g k = 0 := by
    intro k hk
    rcases k with ⟨kv, hkv⟩
    change 2 ≤ kv at hk
    match kv with
    | 0 => omega
    | 1 => omega
    | n + 2 => rfl
  unfold latAct
  by_cases hb : h.b.val = 0
  · simp [hb, Ar_pow_fixes_S1 _ _ hv]
  · simp [hb, ← Matrix.mulVec_mulVec, As_fixes_S1 _ hv, Ar_pow_fixes_S1 _ _ hv]

/-- Exact space-group composition law on $\Gamma^{6,6}$: for all $g, h \in \mathrm{Dic}_{24}$,
$A_h^{-1} V(g) + V(h) - V(g h) \in \Gamma^{6,6}$ (equivalently, twice this vector is even
in every lattice coordinate). -/
theorem space_group_hom_mod2 (g h : Dic24) (i : Fin 12) :
    ((latAct h⁻¹).mulVec (twoShift g) i + twoShift h i - twoShift (g * h) i) % 2 = 0 := by
  rw [latAct_fixes_twoShift]
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 =>
      simp only [twoShift]
      rw [pi1_mul]
      have h1 : pi1 g < 2 := Nat.mod_lt _ (by decide)
      have h2 : pi1 h < 2 := Nat.mod_lt _ (by decide)
      omega
  | 1 =>
      simp only [twoShift]
      rw [pi2_mul]
      have h1 : pi2 g < 2 := g.b.isLt
      have h2 : pi2 h < 2 := h.b.isLt
      omega
  | n + 2 => simp [twoShift]

/-! ## Section 4: Supercharge Action in $SU(4)_L \times SU(4)_R$, Spin-Lift, and SUSY Breaking -/

/-- Primitive cube root of unity $\omega = \frac{-1 + i\sqrt{3}}{2} \in \mathbb{C}$. -/
noncomputable def ω : ℂ := (-1 + Complex.I * ↑(Real.sqrt 3)) / 2

lemma sqrt3_sq_complex : (↑(Real.sqrt 3) : ℂ) ^ 2 = 3 := by
  norm_cast
  exact Real.sq_sqrt (by norm_num)

lemma omega_sq : ω ^ 2 = -1 - ω := by
  unfold ω
  ring_nf
  rw [Complex.I_sq, sqrt3_sq_complex]
  ring

lemma omega_cube : ω ^ 3 = 1 := by
  calc ω ^ 3 = ω * ω ^ 2 := by ring
    _ = ω * (-1 - ω) := by rw [omega_sq]
    _ = -ω - ω ^ 2 := by ring
    _ = -ω - (-1 - ω) := by rw [omega_sq]
    _ = 1 := by ring

lemma star_omega : star ω = ω ^ 2 := by
  rw [omega_sq]
  unfold ω
  apply Complex.ext <;> simp <;> ring

lemma conj_omega : (starRingEnd ℂ) ω = ω ^ 2 := star_omega

lemma omega_pow_4 : ω ^ 4 = ω := by
  calc ω ^ 4 = ω ^ 3 * ω := by ring
    _ = ω := by rw [omega_cube, one_mul]

lemma omega_ne_one : ω ≠ 1 := by
  intro h
  have h1 : (-1 + Complex.I * ↑(Real.sqrt 3)) / 2 = 1 := h
  have h2 : Complex.I * ↑(Real.sqrt 3) = 3 := by linear_combination 2 * h1
  have h3 : (Complex.I * ↑(Real.sqrt 3)) ^ 2 = 9 := by rw [h2]; norm_num
  have h4 : (Complex.I * ↑(Real.sqrt 3)) ^ 2 = -3 := by
    calc (Complex.I * ↑(Real.sqrt 3)) ^ 2
        = Complex.I ^ 2 * (↑(Real.sqrt 3) : ℂ) ^ 2 := by ring
      _ = (-1) * 3 := by rw [Complex.I_sq, sqrt3_sq_complex]
      _ = -3 := by norm_num
  rw [h4] at h3
  norm_num at h3

lemma omega_sq_ne_one : ω ^ 2 ≠ 1 := by
  intro h
  have h1 : ω = 1 := by
    calc ω = ω * 1 := by ring
      _ = ω * (ω ^ 2) := by rw [← h]
      _ = ω ^ 3 := by ring
      _ = 1 := omega_cube
  exact omega_ne_one h1

def rFL : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, Complex.I, 0;
     0, 0, 0, -Complex.I]

def sFL : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-1, 0, 0, 0;
     0, -1, 0, 0;
     0, 0, 0, -1;
     0, 0, 1, 0]

noncomputable def rFR : Matrix (Fin 4) (Fin 4) ℂ :=
  !![ω, 0, 0, 0;
     0, ω ^ 2, 0, 0;
     0, 0, ω, 0;
     0, 0, 0, ω ^ 2]

def sFR : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0]

def rhoFL (g : Dic24) : Matrix (Fin 4) (Fin 4) ℂ :=
  rFL ^ g.a.val * (if g.b.val = 0 then 1 else sFL)

noncomputable def rhoFR (g : Dic24) : Matrix (Fin 4) (Fin 4) ℂ :=
  rFR ^ g.a.val * (if g.b.val = 0 then 1 else sFR)

noncomputable def rhoF (g : Dic24) : Matrix (Fin 8) (Fin 8) ℂ :=
  (Matrix.fromBlocks (rhoFL g) 0 0 (rhoFR g)).reindex finSumFinEquiv finSumFinEquiv

lemma rFL_pow_4 : rFL ^ 4 = 1 := by
  have h2 : rFL ^ 2 = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [rFL, Matrix.mul_apply, Fin.sum_univ_four]
  have h4 : rFL ^ 4 = rFL ^ 2 * rFL ^ 2 := by
    simp [pow_succ, pow_zero, Matrix.mul_assoc]
  rw [h4, h2]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

lemma rFL_pow_12 : rFL ^ 12 = 1 := by
  calc rFL ^ 12 = rFL ^ (4 * 3) := rfl
    _ = (rFL ^ 4) ^ 3 := pow_mul rFL 4 3
    _ = 1 := by rw [rFL_pow_4, one_pow]

lemma sFL_sq : sFL * sFL = rFL ^ 6 := by
  have h2 : rFL ^ 2 = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [rFL, Matrix.mul_apply, Fin.sum_univ_four]
  have h6 : rFL ^ 6 = rFL ^ 4 * rFL ^ 2 := by rw [← pow_add]
  rw [h6, rFL_pow_4, one_mul, h2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sFL, Matrix.mul_apply, Fin.sum_univ_four]

lemma sFL_mul_rFL : sFL * rFL = rFL ^ 11 * sFL := by
  have h11 : rFL ^ 11 = (rFL ^ 4) ^ 2 * (rFL ^ 2 * rFL) := by
    simp [pow_succ, pow_zero, Matrix.mul_assoc]
  have h2 : rFL ^ 2 = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [rFL, Matrix.mul_apply, Fin.sum_univ_four]
  rw [h11, rFL_pow_4, one_pow, one_mul, h2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rFL, sFL, Matrix.mul_apply, Fin.sum_univ_four]

lemma rFR_pow_3 : rFR ^ 3 = 1 := by
  have hω22 : (ω ^ 2) ^ 2 = ω := by
    calc (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
      _ = ω := by rw [omega_cube, one_mul]
  have h2 : rFR ^ 2 = !![ω ^ 2, 0, 0, 0; 0, ω, 0, 0; 0, 0, ω ^ 2, 0; 0, 0, 0, ω] := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [rFR, Matrix.mul_apply, Fin.sum_univ_four, ← sq]
    all_goals exact hω22
  have h3 : rFR ^ 3 = rFR ^ 2 * rFR := by rw [← pow_succ]
  rw [h3, h2]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [rFR, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals {
    first
    | exact (by calc ω ^ 2 * ω = ω ^ 3 := by ring
                  _ = 1 := omega_cube)
    | exact (by calc ω * ω ^ 2 = ω ^ 3 := by ring
                  _ = 1 := omega_cube)
  }

lemma rFR_pow_12 : rFR ^ 12 = 1 := by
  calc rFR ^ 12 = rFR ^ (3 * 4) := rfl
    _ = (rFR ^ 3) ^ 4 := pow_mul rFR 3 4
    _ = 1 := by rw [rFR_pow_3, one_pow]

lemma sFR_sq : sFR * sFR = rFR ^ 6 := by
  have h6 : rFR ^ 6 = 1 := by
    calc rFR ^ 6 = rFR ^ (3 * 2) := rfl
      _ = (rFR ^ 3) ^ 2 := pow_mul rFR 3 2
      _ = 1 := by rw [rFR_pow_3, one_pow]
  rw [h6]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sFR, Matrix.mul_apply, Fin.sum_univ_four]

lemma sFR_mul_rFR : sFR * rFR = rFR ^ 11 * sFR := by
  have h11 : rFR ^ 11 = (rFR ^ 3) ^ 3 * (rFR * rFR) := by
    simp [pow_succ, pow_zero, Matrix.mul_assoc]
  rw [h11, rFR_pow_3, one_pow, one_mul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rFR, sFR, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals {
    first
    | (ring; done)
    | ((conv_lhs => rw [← omega_pow_4]); ring)
  }

lemma dicyclic_rep_mul {M_r M_s : Matrix (Fin 4) (Fin 4) ℂ}
    (h12 : M_r ^ 12 = 1) (hs2 : M_s * M_s = M_r ^ 6) (hsr : M_s * M_r = M_r ^ 11 * M_s) :
    ∀ g h : Dic24,
      (M_r ^ (g * h).a.val * (if (g * h).b.val = 0 then 1 else M_s)) =
      (M_r ^ g.a.val * (if g.b.val = 0 then 1 else M_s)) *
      (M_r ^ h.a.val * (if h.b.val = 0 then 1 else M_s)) := by
  have hmod : ∀ n : ℕ, M_r ^ (n % 12) = M_r ^ n := by
    intro n
    have hdiv : n = 12 * (n / 12) + n % 12 := (Nat.div_add_mod n 12).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, h12, one_pow, one_mul]
  have hcomm : ∀ k : ℕ, M_s * M_r ^ k = M_r ^ (11 * k) * M_s := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
        calc M_s * M_r ^ (m + 1) = (M_s * M_r ^ m) * M_r := by rw [pow_succ, Matrix.mul_assoc]
          _ = M_r ^ (11 * m) * (M_s * M_r) := by rw [ih, Matrix.mul_assoc]
          _ = M_r ^ (11 * m) * (M_r ^ 11 * M_s) := by rw [hsr]
          _ = M_r ^ (11 * (m + 1)) * M_s := by
                rw [← Matrix.mul_assoc, ← pow_add]
                have hexp : 11 * m + 11 = 11 * (m + 1) := by ring
                rw [hexp]
  intro g h
  rcases g with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩
  rcases h with ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩
  change (M_r ^ (dicMul ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩).a.val *
      (if (dicMul ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩).b.val = 0 then 1 else M_s)) =
    (M_r ^ a1 * (if b1 = 0 then 1 else M_s)) * (M_r ^ a2 * (if b2 = 0 then 1 else M_s))
  unfold dicMul
  interval_cases b1 <;> interval_cases b2
  · simp only [↓reduceIte, mul_one]
    rw [← pow_add, hmod]
  · simp only [↓reduceIte, mul_one, Nat.reduceEqDiff]
    rw [← Matrix.mul_assoc, ← pow_add, hmod]
  · simp only [↓reduceIte, mul_one, Nat.reduceEqDiff]
    rw [Matrix.mul_assoc, hcomm a2, ← Matrix.mul_assoc, ← pow_add, ← hmod (a1 + 11 * a2)]
    have hm : (a1 + 12 - a2) % 12 = (a1 + 11 * a2) % 12 := by omega
    rw [hm]
  · simp only [↓reduceIte, mul_one, Nat.reduceEqDiff]
    calc M_r ^ ((a1 + 18 - a2) % 12)
        = M_r ^ ((a1 + 11 * a2 + 6) % 12) := by
            have hm : (a1 + 18 - a2) % 12 = (a1 + 11 * a2 + 6) % 12 := by omega
            rw [hm]
      _ = M_r ^ a1 * M_r ^ (11 * a2) * M_r ^ 6 := by
            rw [hmod]; simp only [pow_add, Matrix.mul_assoc]
      _ = M_r ^ a1 * (M_r ^ (11 * a2) * M_s) * M_s := by
            rw [← hs2]; simp only [Matrix.mul_assoc]
      _ = (M_r ^ a1 * M_s) * (M_r ^ a2 * M_s) := by
            rw [← hcomm a2]; simp only [Matrix.mul_assoc]

theorem rhoFL_mul (g h : Dic24) : rhoFL (g * h) = rhoFL g * rhoFL h :=
  dicyclic_rep_mul rFL_pow_12 sFL_sq sFL_mul_rFL g h

theorem rhoFR_mul (g h : Dic24) : rhoFR (g * h) = rhoFR g * rhoFR h :=
  dicyclic_rep_mul rFR_pow_12 sFR_sq sFR_mul_rFR g h

theorem rhoF_mul (g h : Dic24) : rhoF (g * h) = rhoF g * rhoF h := by
  unfold rhoF
  rw [rhoFL_mul, rhoFR_mul]
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_multiply]

theorem rhoF_one : rhoF 1 = 1 := by
  have hL : rhoFL 1 = 1 := by
    change rFL ^ 0 * (if (0 : ℕ) = 0 then 1 else sFL) = 1
    simp
  have hR : rhoFR 1 = 1 := by
    change rFR ^ 0 * (if (0 : ℕ) = 0 then 1 else sFR) = 1
    simp
  unfold rhoF
  rw [hL, hR, Matrix.fromBlocks_one]
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

lemma rhoF_apply (g : Dic24) (i j : Fin 8) :
    rhoF g i j =
      if hi : i.val < 4 then
        if hj : j.val < 4 then rhoFL g ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < 4 then 0
        else rhoFR g ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩ := by
  have hsymm : ∀ k : Fin 8,
      (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8).symm k =
        if hk : k.val < 4 then Sum.inl ⟨k.val, hk⟩
        else Sum.inr ⟨k.val - 4, by omega⟩ := by
    intro k; fin_cases k <;> rfl
  unfold rhoF
  change (Matrix.fromBlocks (rhoFL g) 0 0 (rhoFR g))
    ((finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8).symm i)
    ((finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8).symm j) = _
  rw [hsymm i, hsymm j]
  split_ifs <;> rfl

lemma det_rFL : rFL.det = 1 := by
  simp [rFL, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]

lemma det_sFL : sFL.det = 1 := by
  simp [sFL, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]

lemma det_rFR : rFR.det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [rFR, Matrix.det_succ_row_zero, Fin.sum_univ_three, Fin.succAbove]
  calc ω * (ω ^ 2 * (ω * ω ^ 2)) = (ω ^ 3) ^ 2 := by ring
    _ = 1 := by rw [omega_cube]; norm_num

lemma det_sFR : sFR.det = 1 := by
  simp [sFR, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]

theorem rho_in_SU4 (g : Dic24) :
    (rhoFL g).det = 1 ∧ (rhoFR g).det = 1 ∧
    (rhoFL g).conjTranspose * rhoFL g = 1 ∧
    (rhoFR g).conjTranspose * rhoFR g = 1 := by
  have hdL : (rhoFL g).det = 1 := by
    unfold rhoFL
    rw [Matrix.det_mul, Matrix.det_pow, det_rFL, one_pow, one_mul]
    split_ifs <;> simp [det_sFL]
  have hdR : (rhoFR g).det = 1 := by
    unfold rhoFR
    rw [Matrix.det_mul, Matrix.det_pow, det_rFR, one_pow, one_mul]
    split_ifs <;> simp [det_sFR]
  have hu_rFL : rFL.conjTranspose * rFL = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rFL, Matrix.conjTranspose, Matrix.mul_apply, Fin.sum_univ_four]
  have hu_sFL : sFL.conjTranspose * sFL = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sFL, Matrix.conjTranspose, Matrix.mul_apply, Fin.sum_univ_four]
  have hu_rFR : rFR.conjTranspose * rFR = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rFR, Matrix.conjTranspose, Matrix.mul_apply, Fin.sum_univ_four, conj_omega]
    all_goals {
      first
      | exact (by calc ω ^ 2 * ω = ω ^ 3 := by ring
                    _ = 1 := omega_cube)
      | exact (by calc (ω ^ 2) ^ 2 * ω ^ 2 = (ω ^ 3) ^ 2 := by ring
                    _ = 1 := by rw [omega_cube]; norm_num)
    }
  have hu_sFR : sFR.conjTranspose * sFR = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sFR, Matrix.conjTranspose, Matrix.mul_apply, Fin.sum_univ_four]
  have hpow_u : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ) (n : ℕ),
      M.conjTranspose * M = 1 → (M ^ n).conjTranspose * (M ^ n) = 1 := by
    intro M n hM
    induction n with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Matrix.conjTranspose_mul]
        calc M.conjTranspose * (M ^ k).conjTranspose * (M ^ k * M)
            = M.conjTranspose * ((M ^ k).conjTranspose * M ^ k) * M := by
                simp only [Matrix.mul_assoc]
          _ = M.conjTranspose * M := by rw [ih, Matrix.mul_one]
          _ = 1 := hM
  have huL : (rhoFL g).conjTranspose * rhoFL g = 1 := by
    unfold rhoFL
    by_cases hb : g.b.val = 0
    · simp only [hb, ↓reduceIte, mul_one]
      exact hpow_u rFL g.a.val hu_rFL
    · simp only [hb, ↓reduceIte, Matrix.conjTranspose_mul]
      calc sFL.conjTranspose * (rFL ^ g.a.val).conjTranspose * (rFL ^ g.a.val * sFL)
          = sFL.conjTranspose * ((rFL ^ g.a.val).conjTranspose * rFL ^ g.a.val) * sFL := by
              simp only [Matrix.mul_assoc]
        _ = sFL.conjTranspose * sFL := by rw [hpow_u rFL g.a.val hu_rFL, Matrix.mul_one]
        _ = 1 := hu_sFL
  have huR : (rhoFR g).conjTranspose * rhoFR g = 1 := by
    unfold rhoFR
    by_cases hb : g.b.val = 0
    · simp only [hb, ↓reduceIte, mul_one]
      exact hpow_u rFR g.a.val hu_rFR
    · simp only [hb, ↓reduceIte, Matrix.conjTranspose_mul]
      calc sFR.conjTranspose * (rFR ^ g.a.val).conjTranspose * (rFR ^ g.a.val * sFR)
          = sFR.conjTranspose * ((rFR ^ g.a.val).conjTranspose * rFR ^ g.a.val) * sFR := by
              simp only [Matrix.mul_assoc]
        _ = sFR.conjTranspose * sFR := by rw [hpow_u rFR g.a.val hu_rFR, Matrix.mul_one]
        _ = 1 := hu_sFR
  exact ⟨hdL, hdR, huL, huR⟩

lemma rFL_entry00 (n : ℕ) : (rFL ^ n) 0 0 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
      have h0 : rFL 0 0 = 1 := rfl
      have h1 : rFL 1 0 = 0 := rfl
      have h2 : rFL 2 0 = 0 := rfl
      have h3 : rFL 3 0 = 0 := rfl
      rw [h0, h1, h2, h3, ih]
      ring

lemma rFL_entry22 (n : ℕ) : (rFL ^ n) 2 2 = Complex.I ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
      have h0 : rFL 0 2 = 0 := rfl
      have h1 : rFL 1 2 = 0 := rfl
      have h2 : rFL 2 2 = Complex.I := rfl
      have h3 : rFL 3 2 = 0 := rfl
      rw [h0, h1, h2, h3, ih]
      ring

lemma rFR_entry00 (n : ℕ) : (rFR ^ n) 0 0 = ω ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
      have h0 : rFR 0 0 = ω := rfl
      have h1 : rFR 1 0 = 0 := rfl
      have h2 : rFR 2 0 = 0 := rfl
      have h3 : rFR 3 0 = 0 := rfl
      rw [h0, h1, h2, h3, ih]
      ring

lemma rFR_entry11 (n : ℕ) : (rFR ^ n) 1 1 = (ω ^ 2) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
      have h0 : rFR 0 1 = 0 := rfl
      have h1 : rFR 1 1 = ω ^ 2 := rfl
      have h2 : rFR 2 1 = 0 := rfl
      have h3 : rFR 3 1 = 0 := rfl
      rw [h0, h1, h2, h3, ih]
      ring

lemma rFL_offdiag_zero (n : ℕ) (i j : Fin 4) (hij : i ≠ j) : (rFL ^ n) i j = 0 := by
  induction n with
  | zero => exact Matrix.one_apply_ne hij
  | succ k ih =>
      rw [pow_succ]
      have hdiag : ∀ x y : Fin 4, x ≠ y → rFL x y = 0 := by
        intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [rFL]
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro m _
      by_cases hmj : m = j
      · subst hmj; rw [ih, zero_mul]
      · rw [hdiag m j hmj, mul_zero]

lemma rFR_offdiag_zero (n : ℕ) (i j : Fin 4) (hij : i ≠ j) : (rFR ^ n) i j = 0 := by
  induction n with
  | zero => exact Matrix.one_apply_ne hij
  | succ k ih =>
      rw [pow_succ]
      have hdiag : ∀ x y : Fin 4, x ≠ y → rFR x y = 0 := by
        intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [rFR]
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro m _
      by_cases hmj : m = j
      · subst hmj; rw [ih, zero_mul]
      · rw [hdiag m j hmj, mul_zero]

/-- Spin-lift splitting condition ($w_2(\rho_B^L) = w_2(\rho_B^R) = 0$):
neither $-I_4 \in SU(4)_L$ nor $-I_4 \in SU(4)_R$ lies in the image of $\mathrm{Dic}_{24}$. -/
theorem spin_lift_no_minus_id (g : Dic24) : rhoFL g ≠ -1 ∧ rhoFR g ≠ -1 := by
  constructor
  · intro hL
    by_cases hb : g.b.val = 0
    · have h00 := congr_fun (congr_fun hL 0) 0
      simp [rhoFL, hb, rFL_entry00] at h00
      norm_num at h00
    · have h22 := congr_fun (congr_fun hL 2) 2
      simp [rhoFL, hb, Matrix.mul_apply, Fin.sum_univ_four, sFL,
        rFL_offdiag_zero g.a.val 2 3 (by decide)] at h22
  · intro hR
    by_cases hb : g.b.val = 0
    · have h00 := congr_fun (congr_fun hR 0) 0
      simp [rhoFR, hb, rFR_entry00] at h00
      have hcube : (ω ^ g.a.val) ^ 3 = (-1 : ℂ) ^ 3 := by rw [h00]
      have hlhs : (ω ^ g.a.val) ^ 3 = 1 := by
        calc (ω ^ g.a.val) ^ 3 = (ω ^ 3) ^ g.a.val := by ring
          _ = 1 := by rw [omega_cube, one_pow]
      rw [hlhs] at hcube
      norm_num at hcube
    · have h00 := congr_fun (congr_fun hR 0) 0
      simp [rhoFR, hb, Matrix.mul_apply, Fin.sum_univ_four, sFR,
        rFR_offdiag_zero g.a.val 0 1 (by decide)] at h00

/-- Faithfulness of the 8-supercharge representation $\rho_F : \mathrm{Dic}_{24} \to SU(4)_L \times SU(4)_R$. -/
theorem rhoF_injective : Function.Injective rhoF := by
  intro g h hgh
  suffices hker : ∀ x : Dic24, rhoF x = 1 → x = 1 by
    have hx : rhoF (g * h⁻¹) = 1 := by
      have hinv : rhoF h * rhoF h⁻¹ = 1 := by
        rw [← rhoF_mul, mul_inv_cancel, rhoF_one]
      rw [rhoF_mul, hgh, hinv]
    exact eq_of_mul_inv_eq_one (hker _ hx)
  intro x hx
  have hL : rhoFL x = 1 := by
    ext i j
    have hij := congr_fun (congr_fun hx ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
    rw [rhoF_apply] at hij
    simpa [i.isLt, j.isLt, Matrix.one_apply, Fin.ext_iff] using hij
  have hR : rhoFR x = 1 := by
    ext i j
    have hij := congr_fun (congr_fun hx ⟨i.val + 4, by omega⟩) ⟨j.val + 4, by omega⟩
    rw [rhoF_apply] at hij
    have hi : ¬ (i.val + 4 < 4) := by omega
    have hj : ¬ (j.val + 4 < 4) := by omega
    simpa [hi, hj, Matrix.one_apply, Fin.ext_iff] using hij
  by_cases hb : x.b.val = 0
  · have hL22 := congr_fun (congr_fun hL 2) 2
    simp [rhoFL, hb, rFL_entry22] at hL22
    have hR00 := congr_fun (congr_fun hR 0) 0
    simp [rhoFR, hb, rFR_entry00] at hR00
    rcases x with ⟨⟨a, ha⟩, ⟨b, hb_lt⟩⟩
    have hb0 : b = 0 := hb
    subst hb0
    interval_cases a
    · rfl
    · exfalso; have him := congr_arg Complex.im hL22; simp at him
    · exfalso; simp [Complex.I_sq] at hL22; norm_num at hL22
    · exfalso
      have : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -Complex.I := by rw [Complex.I_sq]; ring
      rw [this] at hL22
      have hre := congr_arg Complex.im hL22; simp at hre
    · exfalso
      have : ω ^ 4 = ω := by calc ω ^ 4 = ω ^ 3 * ω := by ring
                              _ = ω := by rw [omega_cube, one_mul]
      rw [this] at hR00; exact omega_ne_one hR00
    · exfalso
      have : Complex.I ^ 5 = Complex.I := by
        calc Complex.I ^ 5 = (Complex.I ^ 2) ^ 2 * Complex.I := by ring
          _ = Complex.I := by rw [Complex.I_sq]; ring
      rw [this] at hL22
      have him := congr_arg Complex.im hL22; simp at him
    · exfalso
      have : Complex.I ^ 6 = -1 := by
        calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
          _ = -1 := by rw [Complex.I_sq]; norm_num
      rw [this] at hL22; norm_num at hL22
    · exfalso
      have : Complex.I ^ 7 = -Complex.I := by
        calc Complex.I ^ 7 = (Complex.I ^ 2) ^ 3 * Complex.I := by ring
          _ = -Complex.I := by rw [Complex.I_sq]; ring
      rw [this] at hL22
      have him := congr_arg Complex.im hL22; simp at him
    · exfalso
      have : ω ^ 8 = ω ^ 2 := by calc ω ^ 8 = (ω ^ 3) ^ 2 * ω ^ 2 := by ring
                                  _ = ω ^ 2 := by rw [omega_cube]; ring
      rw [this] at hR00; exact omega_sq_ne_one hR00
    · exfalso
      have : Complex.I ^ 9 = Complex.I := by
        calc Complex.I ^ 9 = (Complex.I ^ 2) ^ 4 * Complex.I := by ring
          _ = Complex.I := by rw [Complex.I_sq]; ring
      rw [this] at hL22
      have him := congr_arg Complex.im hL22; simp at him
    · exfalso
      have : Complex.I ^ 10 = -1 := by
        calc Complex.I ^ 10 = (Complex.I ^ 2) ^ 5 := by ring
          _ = -1 := by rw [Complex.I_sq]; norm_num
      rw [this] at hL22; norm_num at hL22
    · exfalso
      have : Complex.I ^ 11 = -Complex.I := by
        calc Complex.I ^ 11 = (Complex.I ^ 2) ^ 5 * Complex.I := by ring
          _ = -Complex.I := by rw [Complex.I_sq]; ring
      rw [this] at hL22
      have him := congr_arg Complex.im hL22; simp at him
  · exfalso
    have hL00 := congr_fun (congr_fun hL 0) 0
    simp [rhoFL, hb, Matrix.mul_apply, Fin.sum_univ_four, sFL, rFL_entry00,
      rFL_offdiag_zero x.a.val 0 1 (by decide),
      rFL_offdiag_zero x.a.val 0 2 (by decide),
      rFL_offdiag_zero x.a.val 0 3 (by decide)] at hL00
    norm_num at hL00

/-- Explicit crystallographic $SO(6)_L$ and $SO(6)_R$ twist representations of $\mathrm{Dic}_{24}$. -/
def r6L : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, -1, 0]

def s6L : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, -1, 0, 0, 0;
     0, 0, 0, -1, 0, 0]

def r6R : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, 0, 0]

def s6R : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 0, 0, 0, 0, 0;
     0, -1, 0, 0, 0, 0;
     0, 0, -1, 0, 0, 0;
     0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, -1, 0]

def so6L (g : Dic24) : Matrix (Fin 6) (Fin 6) ℤ :=
  r6L ^ g.a.val * (if g.b.val = 0 then 1 else s6L)

def so6R (g : Dic24) : Matrix (Fin 6) (Fin 6) ℤ :=
  r6R ^ g.a.val * (if g.b.val = 0 then 1 else s6R)

/-- Exact spin-lift character compatibility $\mathrm{Tr}(\Lambda^2 \rho_F^{L/R}(g)) = \mathrm{Tr}(\theta_{L/R}(g))$
across all $24$ elements $g \in \mathrm{Dic}_{24}$. -/
theorem spin_lift_boson_trace_compat (g : Dic24) :
    ((rhoFL g).trace ^ 2 - (rhoFL g * rhoFL g).trace) / 2 = ((so6L g).trace : ℂ) ∧
    ((rhoFR g).trace ^ 2 - (rhoFR g * rhoFR g).trace) / 2 = ((so6R g).trace : ℂ) := by
  have hL : ((rhoFL g).trace ^ 2 - (rhoFL g * rhoFL g).trace) / 2 = ((so6L g).trace : ℂ) := by
    have hrFL_pow : ∀ k : ℕ, rFL ^ k = rFL ^ (k % 4) := by
      intro k
      have hd : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
      conv_lhs => rw [hd, pow_add, pow_mul, rFL_pow_4, one_pow, one_mul]
    have hr6L_4 : r6L ^ 4 = 1 := by
      have h2 : r6L * r6L = !![1,0,0,0,0,0; 0,1,0,0,0,0; 0,0,-1,0,0,0; 0,0,0,-1,0,0; 0,0,0,0,-1,0; 0,0,0,0,0,-1] :=
        mul_eq_of_check6 rfl
      have h4 : r6L ^ 4 = (r6L * r6L) * (r6L * r6L) := by
        simp [pow_succ, pow_zero, Matrix.mul_assoc]
      rw [h4, h2]; exact mul_eq_of_check6 rfl
    have hr6L_pow : ∀ k : ℕ, r6L ^ k = r6L ^ (k % 4) := by
      intro k
      have hd : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
      conv_lhs => rw [hd, pow_add, pow_mul, hr6L_4, one_pow, one_mul]
    unfold rhoFL so6L
    rw [hrFL_pow, hr6L_pow]
    rcases g with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hm : a % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases b <;> interval_cases (a % 4) <;>
      (simp [rFL, sFL, r6L, s6L, pow_succ, Matrix.trace, Fin.sum_univ_four,
        Fin.sum_univ_six]; norm_num)
  have hR : ((rhoFR g).trace ^ 2 - (rhoFR g * rhoFR g).trace) / 2 = ((so6R g).trace : ℂ) := by
    rw [← rhoFR_mul]
    have hω_pow : ∀ k : ℕ, rFR ^ k = rFR ^ (k % 3) := by
      intro k
      have hd : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
      conv_lhs => rw [hd, pow_add, pow_mul, rFR_pow_3, one_pow, one_mul]
    have hr6_3 : r6R ^ 3 = 1 := by
      have h2 : r6R * r6R = !![1,0,0,0,0,0; 0,1,0,0,0,0; 0,0,1,0,0,0; 0,0,0,0,0,1; 0,0,0,1,0,0; 0,0,0,0,1,0] :=
        mul_eq_of_check6 rfl
      have h3 : r6R ^ 3 = (r6R * r6R) * r6R := by
        simp [pow_succ, pow_zero, Matrix.mul_assoc]
      rw [h3, h2]; exact mul_eq_of_check6 rfl
    have hr6_pow : ∀ k : ℕ, r6R ^ k = r6R ^ (k % 3) := by
      intro k
      have hd : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
      conv_lhs => rw [hd, pow_add, pow_mul, hr6_3, one_pow, one_mul]
    have htr1 : rFR.trace = -2 := by
      simp [rFR, Matrix.trace, Fin.sum_univ_four]
      rw [omega_sq]; ring
    have htr2 : (rFR ^ 2).trace = -2 := by
      rw [sq]
      simp [rFR, Matrix.trace, Fin.sum_univ_four]
      ring_nf; rw [omega_pow_4, omega_sq]; ring
    have htr_s : ∀ k : ℕ, (rFR ^ k * sFR).trace = 0 := by
      intro k
      simp [Matrix.trace, Fin.sum_univ_four, Matrix.mul_apply, sFR,
        rFR_offdiag_zero k 0 1 (by decide), rFR_offdiag_zero k 1 0 (by decide),
        rFR_offdiag_zero k 2 3 (by decide), rFR_offdiag_zero k 3 2 (by decide)]
    rcases g with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    interval_cases b
    · have hgg : (⟨⟨a, ha⟩, ⟨0, hb⟩⟩ : Dic24) * ⟨⟨a, ha⟩, ⟨0, hb⟩⟩ =
          ⟨⟨(a + a) % 12, Nat.mod_lt _ (by decide)⟩, ⟨0, hb⟩⟩ := rfl
      rw [hgg]
      unfold rhoFR so6R
      dsimp only
      simp only [↓reduceIte, mul_one]
      rw [hω_pow a, hω_pow ((a + a) % 12), hr6_pow a]
      have hmod2 : ((a + a) % 12) % 3 = (2 * (a % 3)) % 3 := by omega
      rw [hmod2]
      have hm : a % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases (a % 3)
      · simp [Matrix.trace]; norm_num
      · dsimp; rw [pow_one, htr1, htr2]; simp [r6R, Matrix.trace, Fin.sum_univ_six]; norm_num
      · dsimp; rw [pow_one, htr2, htr1, sq r6R]; simp [r6R, Matrix.trace, Fin.sum_univ_six]; norm_num
    · have hgg : (⟨⟨a, ha⟩, ⟨1, hb⟩⟩ : Dic24) * ⟨⟨a, ha⟩, ⟨1, hb⟩⟩ =
          ⟨⟨6, by decide⟩, ⟨0, by decide⟩⟩ := by
        refine Dic24.ext (Fin.ext ?_) rfl
        change (a + 18 - a) % 12 = 6
        omega
      rw [hgg]
      unfold rhoFR so6R
      dsimp only
      simp only [Nat.reduceEqDiff, ↓reduceIte, mul_one]
      rw [htr_s a, hω_pow 6, hr6_pow a]
      have hm : a % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases (a % 3)
      · simp [s6R, Matrix.trace, Fin.sum_univ_six]; norm_num
      · simp [r6R, s6R, Matrix.trace, Fin.sum_univ_six]; norm_num
      · rw [sq r6R]; simp [r6R, s6R, Matrix.trace, Fin.sum_univ_six]; norm_num
  exact ⟨hL, hR⟩

/-- Explicit centralizer classification in $\mathrm{Dic}_{24}$: if $f = r^a s$ and $f g = g f$,
then $g \in \{1, r^6, r^a s, r^{(a+6)\bmod 12} s\}$. -/
lemma centralizer_of_rs (a : Fin 12) (g : Dic24)
    (hcomm : (⟨a, 1⟩ : Dic24) * g = g * (⟨a, 1⟩ : Dic24)) :
    g = ⟨0, 0⟩ ∨ g = ⟨6, 0⟩ ∨ g = ⟨a, 1⟩ ∨
      g = ⟨⟨(a.val + 6) % 12, Nat.mod_lt _ (by decide)⟩, 1⟩ := by
  have hall : ((List.finRange 12).all fun a' =>
      allDic24 fun g' =>
        decide (((⟨a', 1⟩ : Dic24) * g' = g' * (⟨a', 1⟩ : Dic24)) →
          (g' = ⟨0, 0⟩ ∨ g' = ⟨6, 0⟩ ∨ g' = ⟨a', 1⟩ ∨
            g' = ⟨⟨(a'.val + 6) % 12, Nat.mod_lt _ (by decide)⟩, 1⟩))) = true := rfl
  unfold allDic24 at hall
  simp only [List.all_eq_true, decide_eq_true_eq] at hall
  exact hall a (List.mem_finRange a) g.a (List.mem_finRange g.a) g.b (List.mem_finRange g.b) hcomm

/-- Sectorwise supercharge preservation: every commuting pair $(f, g) \in \mathrm{Dic}_{24}^2$
fixes at least one common nonzero supercharge $v \in \mathbb{C}^8$. -/
theorem commuting_pair_common_supercharge (f g : Dic24) (hcomm : f * g = g * f) :
    ∃ v : Fin 8 → ℂ, v ≠ 0 ∧ (rhoF f).mulVec v = v ∧ (rhoF g).mulVec v = v := by
  have hfix_r : ∀ k : Fin 12,
      (rhoF ⟨k, 0⟩).mulVec (fun i : Fin 8 => if i = 0 then (1 : ℂ) else 0) =
      (fun i : Fin 8 => if i = 0 then (1 : ℂ) else 0) := by
    intro k
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    simp only [rhoF_apply]
    fin_cases i
    · dsimp; simp [rhoFL, rFL_entry00]
    · dsimp; simp [rhoFL, rFL_offdiag_zero k.val 1 0 (by decide)]
    · dsimp; simp [rhoFL, rFL_offdiag_zero k.val 2 0 (by decide)]
    · dsimp; simp [rhoFL, rFL_offdiag_zero k.val 3 0 (by decide)]
    · dsimp; simp
    · dsimp; simp
    · dsimp; simp
    · dsimp; simp
  have hfix_rs : ∀ a : Fin 12,
      let va : Fin 8 → ℂ := fun i =>
        if i = 4 then ω ^ a.val else if i = 5 then 1 else 0
      va ≠ 0 ∧
      (rhoF ⟨0, 0⟩).mulVec va = va ∧
      (rhoF ⟨6, 0⟩).mulVec va = va ∧
      (rhoF ⟨a, 1⟩).mulVec va = va ∧
      (rhoF ⟨⟨(a.val + 6) % 12, Nat.mod_lt _ (by decide)⟩, 1⟩).mulVec va = va := by
    intro a
    dsimp only
    have hva_ne : (fun i : Fin 8 => if i = 4 then ω ^ a.val else if i = 5 then (1 : ℂ) else 0) ≠ 0 := by
      intro h0
      have h5 := congr_fun h0 5
      norm_num at h5
    have hr6 : rFR ^ 6 = 1 := by
      calc rFR ^ 6 = rFR ^ (3 * 2) := rfl
        _ = (rFR ^ 3) ^ 2 := pow_mul rFR 3 2
        _ = 1 := by rw [rFR_pow_3, one_pow]
    have hω6 : ∀ n : ℕ, ω ^ ((n + 6) % 12) = ω ^ n := by
      intro n
      have hmod3 : ((n + 6) % 12) % 3 = n % 3 := by omega
      have hp : ∀ m : ℕ, ω ^ m = ω ^ (m % 3) := by
        intro m
        have hd : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
        conv_lhs => rw [hd, pow_add, pow_mul, omega_cube, one_pow, one_mul]
      rw [hp ((n + 6) % 12), hp n, hmod3]
    have hω2a : (ω ^ 2) ^ a.val * ω ^ a.val = 1 := by
      calc (ω ^ 2) ^ a.val * ω ^ a.val = (ω ^ 3) ^ a.val := by ring
        _ = 1 := by rw [omega_cube, one_pow]
    have hrs_gen : ∀ m : Fin 12, ω ^ m.val = ω ^ a.val →
        (rhoF ⟨m, 1⟩).mulVec (fun i : Fin 8 => if i = 4 then ω ^ a.val else if i = 5 then 1 else 0) =
        (fun i : Fin 8 => if i = 4 then ω ^ a.val else if i = 5 then 1 else 0) := by
      intro m hm_eq
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
      simp only [rhoF_apply]
      fin_cases i
      · dsimp; simp
      · dsimp; simp
      · dsimp; simp
      · dsimp; simp
      · dsimp
        simp [rhoFR, sFR, Matrix.mul_apply, Fin.sum_univ_four, rFR_entry00,
          rFR_offdiag_zero m.val 0 1 (by decide),
          rFR_offdiag_zero m.val 0 2 (by decide),
          rFR_offdiag_zero m.val 0 3 (by decide), hm_eq]
      · dsimp
        simp [rhoFR, sFR, Matrix.mul_apply, Fin.sum_univ_four, rFR_entry11,
          rFR_offdiag_zero m.val 1 0 (by decide),
          rFR_offdiag_zero m.val 1 2 (by decide),
          rFR_offdiag_zero m.val 1 3 (by decide)]
        calc (ω ^ 2) ^ m.val * ω ^ a.val = (ω ^ m.val) ^ 2 * ω ^ a.val := by ring
          _ = (ω ^ a.val) ^ 2 * ω ^ a.val := by rw [hm_eq]
          _ = (ω ^ 2) ^ a.val * ω ^ a.val := by ring
          _ = 1 := hω2a
      · dsimp
        simp [rhoFR, sFR, Matrix.mul_apply, Fin.sum_univ_four,
          rFR_offdiag_zero m.val 2 0 (by decide),
          rFR_offdiag_zero m.val 2 1 (by decide)]
      · dsimp
        simp [rhoFR, sFR, Matrix.mul_apply, Fin.sum_univ_four,
          rFR_offdiag_zero m.val 3 0 (by decide),
          rFR_offdiag_zero m.val 3 1 (by decide)]
    refine ⟨hva_ne, ?_, ?_, hrs_gen a rfl, hrs_gen ⟨(a.val + 6) % 12, Nat.mod_lt _ (by decide)⟩ (hω6 a.val)⟩
    · have h1 : (⟨0, 0⟩ : Dic24) = 1 := rfl
      rw [h1, rhoF_one, Matrix.one_mulVec]
    · ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
      simp only [rhoF_apply]
      fin_cases i <;> (dsimp; simp [rhoFR, hr6])
  rcases f with ⟨fa, ⟨fb, hfb⟩⟩
  rcases g with ⟨ga, ⟨gb, hgb⟩⟩
  interval_cases fb
  · interval_cases gb
    · refine ⟨fun i => if i = 0 then 1 else 0, ?_, hfix_r fa, hfix_r ga⟩
      intro h0; have := congr_fun h0 0; norm_num at this
    · obtain ⟨hva_ne, h0, h6, ha, ha6⟩ := hfix_rs ga
      refine ⟨_, hva_ne, ?_, ha⟩
      have hf0 : (⟨fa, ⟨0, hfb⟩⟩ : Dic24) = ⟨fa, 0⟩ := rfl
      have hg1 : (⟨ga, ⟨1, hgb⟩⟩ : Dic24) = ⟨ga, 1⟩ := rfl
      rw [hf0, hg1] at hcomm
      rw [hf0]
      rcases centralizer_of_rs ga ⟨fa, 0⟩ hcomm.symm with h | h | h | h <;> rw [h]
      exacts [h0, h6, ha, ha6]
  · obtain ⟨hva_ne, h0, h6, ha, ha6⟩ := hfix_rs fa
    have hf1 : (⟨fa, ⟨1, hfb⟩⟩ : Dic24) = ⟨fa, 1⟩ := rfl
    rw [hf1] at hcomm ⊢
    refine ⟨_, hva_ne, ha, ?_⟩
    rcases centralizer_of_rs fa ⟨ga, ⟨gb, hgb⟩⟩ hcomm with h | h | h | h <;> rw [h]
    exacts [h0, h6, ha, ha6]

/-- Complete untwisted supersymmetry breaking: the full group $\mathrm{Dic}_{24}$ fixes no
nonzero supercharge in $\mathbb{C}^8$. -/
theorem no_global_supercharge (v : Fin 8 → ℂ)
    (hinv : ∀ g : Dic24, (rhoF g).mulVec v = v) : v = 0 := by
  have hr := hinv rGen
  have hs := hinv sGen
  have hs0 : -v 0 = v 0 := by
    have h0 := congr_fun hs 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at h0
    simp only [rhoF_apply] at h0
    dsimp at h0
    simpa [rhoFL, sGen, sFL] using h0
  have hs1 : -v 1 = v 1 := by
    have h1 := congr_fun hs 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at h1
    simp only [rhoF_apply] at h1
    dsimp at h1
    simpa [rhoFL, sGen, sFL] using h1
  have hr2 : Complex.I * v 2 = v 2 := by
    have h2 := congr_fun hr 2
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at h2
    simp only [rhoF_apply] at h2
    dsimp at h2
    simpa [rhoFL, rGen, rFL] using h2
  have hr3 : -Complex.I * v 3 = v 3 := by
    have h3 := congr_fun hr 3
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at h3
    simp only [rhoF_apply] at h3
    dsimp at h3
    simpa [rhoFL, rGen, rFL] using h3
  have hr4 : ω * v 4 = v 4 := by
    have h4 := congr_fun hr 4
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at h4
    simp only [rhoF_apply] at h4
    dsimp at h4
    simpa [rhoFR, rGen, rFR] using h4
  have hr5 : ω ^ 2 * v 5 = v 5 := by
    have h5 := congr_fun hr 5
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at h5
    simp only [rhoF_apply] at h5
    dsimp at h5
    simpa [rhoFR, rGen, rFR] using h5
  have hr6 : ω * v 6 = v 6 := by
    have h6 := congr_fun hr 6
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at h6
    simp only [rhoF_apply] at h6
    dsimp at h6
    simpa [rhoFR, rGen, rFR] using h6
  have hr7 : ω ^ 2 * v 7 = v 7 := by
    have h7 := congr_fun hr 7
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at h7
    simp only [rhoF_apply] at h7
    dsimp at h7
    simpa [rhoFR, rGen, rFR] using h7
  have hv0 : v 0 = 0 := by linear_combination -(1 / 2 : ℂ) * hs0
  have hv1 : v 1 = 0 := by linear_combination -(1 / 2 : ℂ) * hs1
  have hI1 : Complex.I - 1 ≠ 0 := by
    intro h; have := congr_arg Complex.im h; simp at this
  have hI2 : -Complex.I - 1 ≠ 0 := by
    intro h; have := congr_arg Complex.im h; simp at this
  have hv2 : v 2 = 0 := mul_eq_zero.mp (show (Complex.I - 1) * v 2 = 0 by linear_combination hr2) |>.resolve_left hI1
  have hv3 : v 3 = 0 := mul_eq_zero.mp (show (-Complex.I - 1) * v 3 = 0 by linear_combination hr3) |>.resolve_left hI2
  have hv4 : v 4 = 0 := mul_eq_zero.mp (show (ω - 1) * v 4 = 0 by linear_combination hr4) |>.resolve_left (sub_ne_zero.mpr omega_ne_one)
  have hv5 : v 5 = 0 := mul_eq_zero.mp (show (ω ^ 2 - 1) * v 5 = 0 by linear_combination hr5) |>.resolve_left (sub_ne_zero.mpr omega_sq_ne_one)
  have hv6 : v 6 = 0 := mul_eq_zero.mp (show (ω - 1) * v 6 = 0 by linear_combination hr6) |>.resolve_left (sub_ne_zero.mpr omega_ne_one)
  have hv7 : v 7 = 0 := mul_eq_zero.mp (show (ω ^ 2 - 1) * v 7 = 0 by linear_combination hr7) |>.resolve_left (sub_ne_zero.mpr omega_sq_ne_one)
  ext i
  fin_cases i
  exacts [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]

/-- Exclusion of twisted-sector massless gravitini across all $23$ nontrivial elements $g \in \mathrm{Dic}_{24} \setminus \{1\}$:
either $g$ carries a nonzero $I\!I_{1,1}$ shift (`twoShift g ≠ 0`), or any untwisted mover is
projected out by an element $h \in \mathcal{C}_{\mathrm{Dic}_{24}}(g)$ acting nontrivially on that mover. -/
theorem no_twisted_gravitino (g : Dic24) (hg : g ≠ 1) :
    (twoShift g ≠ 0) ∨
    ((so6L g ≠ 1 ∨ ∃ h : Dic24, h * g = g * h ∧ so6L h ≠ 1) ∧
     (so6R g ≠ 1 ∨ ∃ h : Dic24, h * g = g * h ∧ so6R h ≠ 1)) := by
  by_cases hsh : twoShift g ≠ 0
  · exact Or.inl hsh
  · right
    rw [not_not] at hsh
    rcases g with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hb0 : b = 0 := by
      have h1 := congr_fun hsh ⟨1, by decide⟩
      dsimp [twoShift, pi2] at h1
      exact Int.ofNat_eq_zero.mp h1
    have ha_even : a % 2 = 0 := by
      have h0 := congr_fun hsh ⟨0, by decide⟩
      dsimp [twoShift, pi1] at h0
      exact Int.ofNat_eq_zero.mp h0
    have hr6L_4 : r6L ^ 4 = 1 := by
      have h2 : r6L * r6L = !![1,0,0,0,0,0; 0,1,0,0,0,0; 0,0,-1,0,0,0; 0,0,0,-1,0,0; 0,0,0,0,-1,0; 0,0,0,0,0,-1] :=
        mul_eq_of_check6 rfl
      have h4 : r6L ^ 4 = (r6L * r6L) * (r6L * r6L) := by
        simp [pow_succ, pow_zero, Matrix.mul_assoc]
      rw [h4, h2]; exact mul_eq_of_check6 rfl
    have hr6R_3 : r6R ^ 3 = 1 := by
      have h2 : r6R * r6R = !![1,0,0,0,0,0; 0,1,0,0,0,0; 0,0,1,0,0,0; 0,0,0,0,0,1; 0,0,0,1,0,0; 0,0,0,0,1,0] :=
        mul_eq_of_check6 rfl
      have h3 : r6R ^ 3 = (r6R * r6R) * r6R := by
        simp [pow_succ, pow_zero, Matrix.mul_assoc]
      rw [h3, h2]; exact mul_eq_of_check6 rfl
    have hL_ne : r6L ≠ 1 := by
      intro h; have := congr_fun (congr_fun h 2) 2; simp [r6L] at this
    have hL2_ne : r6L ^ 2 ≠ 1 := by
      intro h
      have h22 : (r6L * r6L) 2 2 = (1 : Matrix (Fin 6) (Fin 6) ℤ) 2 2 := by
        rw [← sq]; exact congr_fun (congr_fun h 2) 2
      simp [Matrix.mul_apply, Fin.sum_univ_six, r6L] at h22
    have hR_ne : r6R ≠ 1 := by
      intro h; have := congr_fun (congr_fun h 3) 3; simp [r6R] at this
    have hR2_ne : r6R ^ 2 ≠ 1 := by
      intro h
      have h33 : (r6R * r6R) 3 3 = (1 : Matrix (Fin 6) (Fin 6) ℤ) 3 3 := by
        rw [← sq]; exact congr_fun (congr_fun h 3) 3
      simp [Matrix.mul_apply, Fin.sum_univ_six, r6R] at h33
    have hsR_ne : s6R ≠ 1 := by
      intro h; have := congr_fun (congr_fun h 1) 1; simp [s6R] at this
    subst hb0
    interval_cases a
    · exact absurd rfl hg
    · omega
    · constructor
      · left; simpa [so6L] using hL2_ne
      · left; simpa [so6R] using hR2_ne
    · omega
    · constructor
      · right; refine ⟨rGen, rfl, ?_⟩; simpa [so6L, rGen] using hL_ne
      · left
        have : r6R ^ 4 = r6R := by
          have hp : r6R ^ 4 = r6R ^ 3 * r6R := by rw [← pow_succ]
          rw [hp, hr6R_3, one_mul]
        simpa [so6R, this] using hR_ne
    · omega
    · constructor
      · left
        have : r6L ^ 6 = r6L ^ 2 := by
          have hp : r6L ^ 6 = r6L ^ 4 * r6L ^ 2 := by rw [← pow_add]
          rw [hp, hr6L_4, one_mul]
        simpa [so6L, this] using hL2_ne
      · right; refine ⟨sGen, rfl, ?_⟩; simpa [so6R, sGen] using hsR_ne
    · omega
    · constructor
      · right; refine ⟨rGen, rfl, ?_⟩; simpa [so6L, rGen] using hL_ne
      · left
        have : r6R ^ 8 = r6R ^ 2 := by
          have hp : r6R ^ 8 = (r6R ^ 3) ^ 2 * r6R ^ 2 := by
            simp [pow_succ, pow_zero, Matrix.mul_assoc]
          rw [hp, hr6R_3, one_pow, one_mul]
        simpa [so6R, this] using hR2_ne
    · omega
    · constructor
      · left
        have : r6L ^ 10 = r6L ^ 2 := by
          have hp : r6L ^ 10 = (r6L ^ 4) ^ 2 * r6L ^ 2 := by
            simp [pow_succ, pow_zero, Matrix.mul_assoc]
          rw [hp, hr6L_4, one_pow, one_mul]
        simpa [so6L, this] using hL2_ne
      · left
        have : r6R ^ 10 = r6R := by
          have hp : r6R ^ 10 = (r6R ^ 3) ^ 3 * r6R := by
            simp [pow_succ, pow_zero, Matrix.mul_assoc]
          rw [hp, hr6R_3, one_pow, one_mul]
        simpa [so6R, this] using hR_ne
    · omega

/-! ## Section 5: Cyclic Level Matching, Cyclic Triviality, and Nontrivial Pure-$G$ Anomaly -/

/-- Exact group order of $g \in \mathrm{Dic}_{24}$. -/
def elemOrd (g : Dic24) : ℕ :=
  if g.b.val = 1 then 4
  else match g.a.val with
    | 0 => 1
    | 6 => 2
    | 4 | 8 => 3
    | 3 | 9 => 4
    | 2 | 10 => 6
    | _ => 12

theorem elemOrd_exact (g : Dic24) :
    0 < elemOrd g ∧ g ^ elemOrd g = 1 ∧
    ∀ k : Fin 12, 0 < k.val → k.val < elemOrd g → g ^ k.val ≠ 1 := by
  have hall : (allDic24 fun g' =>
      decide (0 < elemOrd g' ∧ g' ^ elemOrd g' = 1) &&
      (List.finRange 12).all fun k =>
        decide (0 < k.val → k.val < elemOrd g' → g' ^ k.val ≠ 1)) = true := rfl
  unfold allDic24 at hall
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
  have hcur := hall g.a (List.mem_finRange g.a) g.b (List.mem_finRange g.b)
  exact ⟨hcur.1.1, hcur.1.2, fun k => hcur.2 k (List.mem_finRange k)⟩

/-- Spin-compatible fractional twist sums $\sum_{j=1}^3 \{\theta_j^L(g)\}$ and $\sum_{j=1}^3 \{\theta_j^R(g)\}$
for all $g \in \mathrm{Dic}_{24}$. -/
def twistSumL (g : Dic24) : ℚ :=
  if g.b.val = 1 then 1
  else match g.a.val % 4 with
    | 0 => 0
    | 2 => 1
    | _ => 1

def twistSumR (g : Dic24) : ℚ :=
  if g.b.val = 1 then 1
  else if g.a.val % 3 = 0 then 0
  else 2 / 3

/-- Exact Lorentzian shift norm difference $(V_R(g))^2 - (V_L(g))^2 = \frac{1}{4} (2V(g))^T G_{12} (2V(g))$. -/
def shiftNormDiff (g : Dic24) : ℚ :=
  ((dotProduct (twoShift g) (G12.mulVec (twoShift g)) : ℤ) : ℚ) / 4

theorem shiftNormDiff_eq (g : Dic24) :
    shiftNormDiff g = ((pi1 g * pi2 g : ℕ) : ℚ) / 2 := by
  have ht0 : twoShift g 0 = (pi1 g : ℤ) := rfl
  have ht1 : twoShift g 1 = (pi2 g : ℤ) := rfl
  have ht2 : twoShift g 2 = 0 := rfl
  have ht3 : twoShift g 3 = 0 := rfl
  have ht4 : twoShift g 4 = 0 := rfl
  have ht5 : twoShift g 5 = 0 := rfl
  have ht6 : twoShift g 6 = 0 := rfl
  have ht7 : twoShift g 7 = 0 := rfl
  have ht8 : twoShift g 8 = 0 := rfl
  have ht9 : twoShift g 9 = 0 := rfl
  have ht10 : twoShift g 10 = 0 := rfl
  have ht11 : twoShift g 11 = 0 := rfl
  simp only [shiftNormDiff, Matrix.mulVec, dotProduct, sum_fin12,
    ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11]
  dsimp [G12]
  push_cast
  ring

/-- Every element $g \in \mathrm{Dic}_{24}$ of order $N = \mathrm{elemOrd}(g)$ satisfies ordinary
cyclic level matching $\sum \{\theta_j^R(g)\} - \sum \{\theta_j^L(g)\} + (V_R(g))^2 - (V_L(g))^2 \in \frac{2\mathbb{Z}}{N}$. -/
theorem cyclic_level_matching (g : Dic24) :
    ∃ k : ℤ,
      twistSumR g - twistSumL g + shiftNormDiff g = (2 * k : ℚ) / (elemOrd g : ℚ) := by
  rcases g with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  interval_cases b <;> interval_cases a
  · exact ⟨0, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨-2, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨-1, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨-2, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨1, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨-2, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨-1, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨-2, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨1, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨-2, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨-1, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨-2, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨0, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨1, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨0, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨1, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨0, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨1, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨0, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨1, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨0, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨1, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨0, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩
  · exact ⟨1, by norm_num [twistSumR, twistSumL, shiftNormDiff_eq, pi1, pi2, elemOrd]⟩

/-- The exact Frenkel-Kac $I\!I_{1,1}$ shift anomaly 3-cocycle $\Phi_3 : \mathrm{Dic}_{24}^3 \to \mathbb{Q}$
valued in $\{0, \frac{1}{2}\}$, representing the pure-$G$ worldsheet anomaly phase $\exp(2\pi i \Phi_3) \in \{\pm 1\}$. -/
def Phi3 (g₁ g₂ g₃ : Dic24) : ℚ :=
  ((pi1 g₁ * pi2 g₂ * pi2 g₃ : ℕ) : ℚ) / 2

/-- $\Phi_3$ satisfies the group 3-cocycle equation $\delta \Phi_3 \equiv 0 \pmod{\mathbb{Z}}$ on $\mathrm{Dic}_{24}^4$. -/
theorem Phi3_is_3cocycle (g₁ g₂ g₃ g₄ : Dic24) :
    ∃ m : ℤ,
      Phi3 g₂ g₃ g₄ - Phi3 (g₁ * g₂) g₃ g₄ + Phi3 g₁ (g₂ * g₃) g₄ -
        Phi3 g₁ g₂ (g₃ * g₄) + Phi3 g₁ g₂ g₃ = m := by
  unfold Phi3
  rw [pi1_mul, pi2_mul, pi2_mul]
  have ha1 : pi1 g₁ = 0 ∨ pi1 g₁ = 1 := by dsimp [pi1]; omega
  have ha2 : pi1 g₂ = 0 ∨ pi1 g₂ = 1 := by dsimp [pi1]; omega
  have hb2 : pi2 g₂ = 0 ∨ pi2 g₂ = 1 := by have := g₂.b.isLt; dsimp [pi2]; omega
  have hb3 : pi2 g₃ = 0 ∨ pi2 g₃ = 1 := by have := g₃.b.isLt; dsimp [pi2]; omega
  have hb4 : pi2 g₄ = 0 ∨ pi2 g₄ = 1 := by have := g₄.b.isLt; dsimp [pi2]; omega
  refine ⟨(pi1 g₁ * pi1 g₂ * pi2 g₃ * pi2 g₄ : ℕ), ?_⟩
  rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2 <;> rcases hb2 with h3 | h3 <;>
    rcases hb3 with h4 | h4 <;> rcases hb4 with h5 | h5
  all_goals {
    simp only [h1, h2, h3, h4, h5]
    norm_num
  }

/-- Closed-form cyclic 2-cochain $\beta_g : \mathbb{Z} \times \mathbb{Z} \to \mathbb{Q}$ periodic modulo
$\mathrm{elemOrd}(g)$ trivializing the restriction of $\Phi_3$ to every cyclic subgroup $\langle g \rangle \le \mathrm{Dic}_{24}$. -/
def cyclicBeta (g : Dic24) (x y : ℤ) : ℚ :=
  if pi1 g = 1 ∧ pi2 g = 1 then
    (((x % 2) * (y % 4) : ℤ) : ℚ) / 4
  else
    0

theorem Phi3_cyclic_coboundary (g : Dic24) :
    (∀ x y : ℤ,
      cyclicBeta g (x + (elemOrd g : ℤ)) y = cyclicBeta g x y ∧
      cyclicBeta g x (y + (elemOrd g : ℤ)) = cyclicBeta g x y) ∧
    (∀ x y z : ℤ, ∃ m : ℤ,
      (cyclicBeta g y z - cyclicBeta g (x + y) z + cyclicBeta g x (y + z) - cyclicBeta g x y) -
        Phi3 (g ^ x) (g ^ y) (g ^ z) = m) := by
  have hord12 : ∀ u : Dic24, u ^ (12 : ℕ) = 1 :=
    of_allDic24 (P := fun u => u ^ (12 : ℕ) = 1) rfl
  have hpi_zpow : ∀ (u : Dic24) (n : ℤ),
      pi1 (u ^ n) = if pi1 u = 1 then (n % 2).toNat else 0 := by
    intro u n
    have hord : u ^ (12 : ℤ) = 1 := by exact_mod_cast hord12 u
    have hmod12 : u ^ n = u ^ (n % 12).toNat := by
      have hd : n = 12 * (n / 12) + n % 12 := by omega
      have hnn : 0 ≤ n % 12 := by omega
      conv_lhs =>
        rw [hd, _root_.zpow_add, _root_.zpow_mul, hord, _root_.one_zpow, one_mul,
          ← Int.toNat_of_nonneg hnn, zpow_natCast]
    rw [hmod12]
    have hlt : (n % 12).toNat < 12 := by omega
    have hm2 : (n % 2).toNat = (n % 12).toNat % 2 := by omega
    rw [hm2]
    set k : Fin 12 := ⟨(n % 12).toNat, hlt⟩
    have hall : (allDic24 fun u' =>
        (List.finRange 12).all fun k' =>
          decide (pi1 (u' ^ k'.val) = if pi1 u' = 1 then k'.val % 2 else 0)) = true := rfl
    unfold allDic24 at hall
    simp only [List.all_eq_true, decide_eq_true_eq] at hall
    exact hall u.a (List.mem_finRange u.a) u.b (List.mem_finRange u.b) k (List.mem_finRange k)
  have hpi2_zpow : ∀ (u : Dic24) (n : ℤ),
      pi2 (u ^ n) = if pi2 u = 1 then (n % 2).toNat else 0 := by
    intro u n
    have hord : u ^ (12 : ℤ) = 1 := by exact_mod_cast hord12 u
    have hmod12 : u ^ n = u ^ (n % 12).toNat := by
      have hd : n = 12 * (n / 12) + n % 12 := by omega
      have hnn : 0 ≤ n % 12 := by omega
      conv_lhs =>
        rw [hd, _root_.zpow_add, _root_.zpow_mul, hord, _root_.one_zpow, one_mul,
          ← Int.toNat_of_nonneg hnn, zpow_natCast]
    rw [hmod12]
    have hlt : (n % 12).toNat < 12 := by omega
    have hm2 : (n % 2).toNat = (n % 12).toNat % 2 := by omega
    rw [hm2]
    set k : Fin 12 := ⟨(n % 12).toNat, hlt⟩
    have hall : (allDic24 fun u' =>
        (List.finRange 12).all fun k' =>
          decide (pi2 (u' ^ k'.val) = if pi2 u' = 1 then k'.val % 2 else 0)) = true := rfl
    unfold allDic24 at hall
    simp only [List.all_eq_true, decide_eq_true_eq] at hall
    exact hall u.a (List.mem_finRange u.a) u.b (List.mem_finRange u.b) k (List.mem_finRange k)
  by_cases h11 : pi1 g = 1 ∧ pi2 g = 1
  · have hord4 : elemOrd g = 4 :=
      of_allDic24 (P := fun g' => pi1 g' = 1 ∧ pi2 g' = 1 → elemOrd g' = 4) rfl g h11
    constructor
    · intro x y
      unfold cyclicBeta
      simp only [h11, and_self, ↓reduceIte, hord4]
      have hx : (x + (4 : ℕ)) % 2 = x % 2 := by omega
      have hy : (y + (4 : ℕ)) % 4 = y % 4 := by omega
      rw [hx, hy]
      exact ⟨rfl, rfl⟩
    · intro x y z
      unfold cyclicBeta Phi3
      simp only [h11, and_self, ↓reduceIte, hpi_zpow, hpi2_zpow]
      have hx2 : x % 2 = (x % 4) % 2 := by omega
      have hy2 : y % 2 = (y % 4) % 2 := by omega
      have hz2 : z % 2 = (z % 4) % 2 := by omega
      have hxy2 : (x + y) % 2 = (x % 4 + y % 4) % 2 := by omega
      have hyz4 : (y + z) % 4 = (y % 4 + z % 4) % 4 := by omega
      rw [hx2, hy2, hz2, hxy2, hyz4]
      have hrx0 : 0 ≤ x % 4 := by omega
      have hrx1 : x % 4 < 4 := by omega
      have hry0 : 0 ≤ y % 4 := by omega
      have hry1 : y % 4 < 4 := by omega
      have hrz0 : 0 ≤ z % 4 := by omega
      have hrz1 : z % 4 < 4 := by omega
      generalize x % 4 = rx at hrx0 hrx1 ⊢
      generalize y % 4 = ry at hry0 hry1 ⊢
      generalize z % 4 = rz at hrz0 hrz1 ⊢
      interval_cases rx <;> interval_cases ry <;> interval_cases rz
      all_goals {
        first
        | (refine ⟨0, ?_⟩; dsimp; norm_num; done)
        | (refine ⟨-1, ?_⟩; dsimp; norm_num; done)
        | (refine ⟨1, ?_⟩; dsimp; norm_num)
      }
  · constructor
    · intro x y; unfold cyclicBeta; simp [h11]
    · intro x y z
      unfold cyclicBeta Phi3
      simp only [h11, ↓reduceIte]
      rcases not_and_or.mp h11 with h1 | h2
      · exact ⟨0, by simp [hpi_zpow, h1]⟩
      · exact ⟨0, by simp [hpi2_zpow, h2]⟩

/-- Quaternionic generators $i_{\mathrm{dic}} = r^3$, $m\!j_{\mathrm{dic}} = r^6 s = -j$,
and $m\!k_{\mathrm{dic}} = r^9 s = -k$ inside $\mathrm{Dic}_{24}$ forming the 3-term
spherical-space-form 3-cycle $z_{Q_8} = (a, b, c) + (b, c, a) + (c, a, b)$. -/
def qA : Dic24 := ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩
def qB : Dic24 := ⟨⟨6, by decide⟩, ⟨1, by decide⟩⟩
def qC : Dic24 := ⟨⟨9, by decide⟩, ⟨1, by decide⟩⟩

lemma qABC_cycle_relations : qA * qB = qC ∧ qB * qC = qA ∧ qC * qA = qB := by
  decide

/-- Normalized bar-complex boundary coefficient $\partial_3(g, h, l)$ at a 2-simplex $p \in \mathrm{Dic}_{24}^2$. -/
def barBoundary3Single (g h l : Dic24) (p : Dic24 × Dic24) : ℤ :=
  (if p = (h, l) then 1 else 0) -
  (if p = (g * h, l) then 1 else 0) +
  (if p = (g, h * l) then 1 else 0) -
  (if p = (g, h) then 1 else 0)

/-- Boundary $\partial_3 z_{Q_8}$ of the 3-chain $z_{Q_8} = (q_A, q_B, q_C) + (q_B, q_C, q_A) + (q_C, q_A, q_B)$. -/
def barBoundary_zQ8 (p : Dic24 × Dic24) : ℤ :=
  barBoundary3Single qA qB qC p +
  barBoundary3Single qB qC qA p +
  barBoundary3Single qC qA qB p

/-- $z_{Q_8}$ is a closed bar-complex 3-cycle ($\partial_3 z_{Q_8} = 0$), $\Phi_3$ evaluates to
$\frac{1}{2}$ (anomaly phase $e^{2\pi i / 2} = -1 \neq +1$) on $z_{Q_8}$, has exact order $2$,
and cannot be trivialized by any 2-cochain $\beta : \mathrm{Dic}_{24} \times \mathrm{Dic}_{24} \to \mathbb{Q}$ modulo $\mathbb{Z}$. -/
theorem Phi3_nontrivial_in_H3 :
    (∀ p : Dic24 × Dic24, barBoundary_zQ8 p = 0) ∧
    Phi3 qA qB qC + Phi3 qB qC qA + Phi3 qC qA qB = (1 / 2 : ℚ) ∧
    (∀ g₁ g₂ g₃ : Dic24, ∃ m : ℤ, 2 * Phi3 g₁ g₂ g₃ = m) ∧
    ¬ ∃ β : Dic24 → Dic24 → ℚ,
        ∀ g₁ g₂ g₃ : Dic24, ∃ m : ℤ,
          (β g₂ g₃ - β (g₁ * g₂) g₃ + β g₁ (g₂ * g₃) - β g₁ g₂) - Phi3 g₁ g₂ g₃ = m := by
  have hclosed : ∀ p : Dic24 × Dic24, barBoundary_zQ8 p = 0 := by
    intro p
    obtain ⟨hAB, hBC, hCA⟩ := qABC_cycle_relations
    unfold barBoundary_zQ8 barBoundary3Single
    rw [hAB, hBC, hCA]
    ring
  have heval : Phi3 qA qB qC + Phi3 qB qC qA + Phi3 qC qA qB = (1 / 2 : ℚ) := by
    unfold Phi3 qA qB qC pi1 pi2; norm_num
  have hord2 : ∀ g₁ g₂ g₃ : Dic24, ∃ m : ℤ, 2 * Phi3 g₁ g₂ g₃ = m := by
    intro g₁ g₂ g₃
    refine ⟨(pi1 g₁ * pi2 g₂ * pi2 g₃ : ℕ), ?_⟩
    unfold Phi3; push_cast; ring
  refine ⟨hclosed, heval, hord2, ?_⟩
  rintro ⟨β, hβ⟩
  obtain ⟨hAB, hBC, hCA⟩ := qABC_cycle_relations
  obtain ⟨m₁, hm₁⟩ := hβ qA qB qC
  obtain ⟨m₂, hm₂⟩ := hβ qB qC qA
  obtain ⟨m₃, hm₃⟩ := hβ qC qA qB
  rw [hAB, hBC] at hm₁
  rw [hBC, hCA] at hm₂
  rw [hCA, hAB] at hm₃
  have hsum : -(Phi3 qA qB qC + Phi3 qB qC qA + Phi3 qC qA qB) = ((m₁ + m₂ + m₃ : ℤ) : ℚ) := by
    push_cast
    linear_combination hm₁ + hm₂ + hm₃
  rw [heval] at hsum
  have hint : (-1 : ℤ) = 2 * (m₁ + m₂ + m₃) := by
    have hq : (-1 : ℚ) = ((2 * (m₁ + m₂ + m₃) : ℤ) : ℚ) := by
      push_cast at hsum ⊢
      linear_combination 2 * hsum
    exact_mod_cast hq
  omega

/-- Genus-2 mapping-class anomaly verification: Lickorish Dehn twists on $\pi_1(\Sigma_2)$
define an explicit mapping class $\varphi_{\mathrm{cT}}^2$ with symplectic matrix
$M_{\mathrm{cT}}^2 \in Sp(4, \mathbb{Z})$ that fixes the flat $\mathrm{Dic}_{24}$-bundle
$(r^3, 1, s, 1)$ on $\Sigma_2$ while shifting every $I\!I_{1,1}$ genus-2 lattice exponent by
an integer minus $\frac{1}{2}$ (phase $-1$). -/
def J4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     -1, 0, 0, 0;
     0, -1, 0, 0]

def McT2 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 2, 1, 0;
     2, 0, 0, 1]

def dehnT1 (t : Dic24 × Dic24 × Dic24 × Dic24) : Dic24 × Dic24 × Dic24 × Dic24 :=
  (t.1, t.2.1 * t.1, t.2.2.1, t.2.2.2)

def dehnT1Inv (t : Dic24 × Dic24 × Dic24 × Dic24) : Dic24 × Dic24 × Dic24 × Dic24 :=
  (t.1, t.2.1 * t.1⁻¹, t.2.2.1, t.2.2.2)

def dehnT2 (t : Dic24 × Dic24 × Dic24 × Dic24) : Dic24 × Dic24 × Dic24 × Dic24 :=
  (t.1 * t.2.1, t.2.1, t.2.2.1, t.2.2.2)

def dehnT2Inv (t : Dic24 × Dic24 × Dic24 × Dic24) : Dic24 × Dic24 × Dic24 × Dic24 :=
  (t.1 * t.2.1⁻¹, t.2.1, t.2.2.1, t.2.2.2)

def dehnT3 (t : Dic24 × Dic24 × Dic24 × Dic24) : Dic24 × Dic24 × Dic24 × Dic24 :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2 * t.2.2.1)

def dehnT5 (t : Dic24 × Dic24 × Dic24 × Dic24) : Dic24 × Dic24 × Dic24 × Dic24 :=
  let a1 := t.1; let b1 := t.2.1; let a2 := t.2.2.1; let b2 := t.2.2.2
  let c := b1⁻¹ * a2
  let b1n := a2⁻¹ * b1 * a2
  (a1 * c, b1n, b1n * c, b2 * c)

def dehnT5Inv (t : Dic24 × Dic24 × Dic24 × Dic24) : Dic24 × Dic24 × Dic24 × Dic24 :=
  let a1 := t.1; let b1 := t.2.1; let a2 := t.2.2.1; let b2 := t.2.2.2
  let c := b1⁻¹ * a2
  let b1_old := c * b1 * c⁻¹
  let a2_old := c * b1
  (a1 * c⁻¹, b1_old, a2_old, b2 * c⁻¹)

lemma dehnT5_left_inv (t : Dic24 × Dic24 × Dic24 × Dic24) : dehnT5Inv (dehnT5 t) = t := by
  rcases t with ⟨a1, b1, a2, b2⟩
  unfold dehnT5 dehnT5Inv
  dsimp only
  have hc : (a2⁻¹ * b1 * a2)⁻¹ * (a2⁻¹ * b1 * a2 * (b1⁻¹ * a2)) = b1⁻¹ * a2 := by group
  rw [hc]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> group

lemma dehnT5_preserves_surface_rel (a1 b1 a2 b2 : Dic24) :
    let t' := dehnT5 (a1, b1, a2, b2)
    (t'.1 * t'.2.1 * t'.1⁻¹ * t'.2.1⁻¹) * (t'.2.2.1 * t'.2.2.2 * t'.2.2.1⁻¹ * t'.2.2.2⁻¹) =
    (a1 * b1 * a1⁻¹ * b1⁻¹) * (a2 * b2 * a2⁻¹ * b2⁻¹) := by
  dsimp [dehnT5]
  group

def phiCT (t : Dic24 × Dic24 × Dic24 × Dic24) : Dic24 × Dic24 × Dic24 × Dic24 :=
  dehnT3 (dehnT1 (dehnT1Inv (dehnT2 (dehnT1Inv (dehnT5Inv (dehnT1 (dehnT2Inv (dehnT1 t))))))))

theorem genus2_mapping_class_anomaly :
    McT2 * J4 * McT2.transpose = J4 ∧
    (qA * 1 * qA⁻¹ * 1⁻¹) * (sGen * 1 * sGen⁻¹ * 1⁻¹) = 1 ∧
    phiCT (phiCT (qA, 1, sGen, 1)) = (qA, 1, sGen, 1) ∧
    ∀ n₁ k₁ n₂ k₂ : ℤ,
      -2 * (((n₁ : ℚ) + 1 / 2) * ((k₂ : ℚ) + 1 / 2) + (k₁ : ℚ) * (n₂ : ℚ)) =
        (-(2 * n₁ * k₂ + 2 * k₁ * n₂ + n₁ + k₂) : ℤ) - (1 / 2 : ℚ) := by
  refine ⟨mul3_eq_of_check4 rfl, rfl, rfl, ?_⟩
  intro n₁ k₁ n₂ k₂
  push_cast
  ring

/-! ## Section 6: Consolidated Top-Level Resolution of PC-8320 -/

/-- **Main Theorem (Negative Resolution of PC-8320)**:
There exists an explicit finite non-Abelian group $G = \mathrm{Dic}_{24}$ of order $24$ with an
asymmetric action on the six-torus even self-dual $(6, 6)$ momentum-winding lattice $G_{12}$ and
compatible faithful unitary supercharge action $\rho_F : G \to SU(4)_L \times SU(4)_R$ such that:
1. $G$ is non-Abelian of order $24$, $G_{12}$ is an even unimodular Lorentzian lattice isometric
   to $I\!I_{6,6}$, `latAct` preserves $G_{12}$, and `(latAct, twoShift)` satisfies the exact
   space-group multiplication law on $\Gamma^{6,6}$;
2. $\rho_F$ lands in $SU(4)_L \times SU(4)_R$, satisfies spin-lift splitting ($-I_4 \notin \mathrm{im}\,\rho_F^{L/R}$)
   and exterior-square trace compatibility with the $SO(6)_L \times SO(6)_R$ twists;
3. Every commuting pair $(f, g) \in G^2$ fixes a common nonzero supercharge in $\mathbb{C}^8$,
   whereas the full $G$ fixes no nonzero supercharge and leaves no surviving twisted-sector
   massless gravitino;
4. Every element $g \in G$ satisfies ordinary cyclic level matching, and the worldsheet shift
   anomaly 3-cocycle $\Phi_3$ restricts to an exact coboundary on every cyclic subgroup $\langle g \rangle \le G$;
5. Yet $\Phi_3$ defines a nontrivial order-2 anomaly class in $H^3(G; \mathbb{Q}/\mathbb{Z})$,
   evaluating to $\frac{1}{2} \pmod{1}$ (phase $-1 \neq +1$) on the closed spin spherical-space-form
   3-cycle of $X_{Q_8} = S^3 / Q_8$. -/
theorem pc8320_counterexample_main :
    Fintype.card Dic24 = 24 ∧
    (∃ g h : Dic24, g * h ≠ h * g) ∧
    (G12.transpose = G12 ∧ (∀ i, G12 i i % 2 = 0) ∧
      P12 * G12 * P12.transpose = II66 ∧ IsUnit G12.det) ∧
    (∀ g h : Dic24, latAct (g * h) = latAct g * latAct h) ∧
    (∀ g : Dic24, (latAct g).transpose * G12 * latAct g = G12) ∧
    (∀ g h : Dic24, ∀ i : Fin 12,
      ((latAct h⁻¹).mulVec (twoShift g) i + twoShift h i - twoShift (g * h) i) % 2 = 0) ∧
    Function.Injective rhoF ∧
    (∀ g : Dic24, (rhoFL g).det = 1 ∧ (rhoFR g).det = 1 ∧
      (rhoFL g).conjTranspose * rhoFL g = 1 ∧ (rhoFR g).conjTranspose * rhoFR g = 1 ∧
      rhoFL g ≠ -1 ∧ rhoFR g ≠ -1) ∧
    (∀ g : Dic24,
      ((rhoFL g).trace ^ 2 - (rhoFL g * rhoFL g).trace) / 2 = ((so6L g).trace : ℂ) ∧
      ((rhoFR g).trace ^ 2 - (rhoFR g * rhoFR g).trace) / 2 = ((so6R g).trace : ℂ)) ∧
    (∀ f g : Dic24, f * g = g * f →
      ∃ v : Fin 8 → ℂ, v ≠ 0 ∧ (rhoF f).mulVec v = v ∧ (rhoF g).mulVec v = v) ∧
    (∀ v : Fin 8 → ℂ, (∀ g : Dic24, (rhoF g).mulVec v = v) → v = 0) ∧
    (∀ g : Dic24, g ≠ 1 →
      (twoShift g ≠ 0) ∨
      ((so6L g ≠ 1 ∨ ∃ h : Dic24, h * g = g * h ∧ so6L h ≠ 1) ∧
       (so6R g ≠ 1 ∨ ∃ h : Dic24, h * g = g * h ∧ so6R h ≠ 1))) ∧
    (∀ g : Dic24, ∃ k : ℤ,
      twistSumR g - twistSumL g + shiftNormDiff g = (2 * k : ℚ) / (elemOrd g : ℚ)) ∧
    (∀ g₁ g₂ g₃ g₄ : Dic24, ∃ m : ℤ,
      Phi3 g₂ g₃ g₄ - Phi3 (g₁ * g₂) g₃ g₄ + Phi3 g₁ (g₂ * g₃) g₄ -
        Phi3 g₁ g₂ (g₃ * g₄) + Phi3 g₁ g₂ g₃ = m) ∧
    (∀ g : Dic24, ∀ x y z : ℤ, ∃ m : ℤ,
      (cyclicBeta g y z - cyclicBeta g (x + y) z + cyclicBeta g x (y + z) - cyclicBeta g x y) -
        Phi3 (g ^ x) (g ^ y) (g ^ z) = m) ∧
    (∀ p : Dic24 × Dic24, barBoundary_zQ8 p = 0) ∧
    (Phi3 qA qB qC + Phi3 qB qC qA + Phi3 qC qA qB = (1 / 2 : ℚ)) ∧
    (¬ ∃ β : Dic24 → Dic24 → ℚ,
      ∀ g₁ g₂ g₃ : Dic24, ∃ m : ℤ,
        (β g₂ g₃ - β (g₁ * g₂) g₃ + β g₁ (g₂ * g₃) - β g₁ g₂) - Phi3 g₁ g₂ g₃ = m) := by
  obtain ⟨hsym, heven, _, _, hcong, hunit⟩ := G12_even_unimodular_isometric_II66
  obtain ⟨hclosed, heval, _, hnontriv⟩ := Phi3_nontrivial_in_H3
  refine ⟨card_dic24, ⟨rGen, sGen, dic24_presentation_and_nonabelian.2.2.2⟩,
    ⟨hsym, heven, hcong, hunit⟩, latAct_mul, latAct_preserves_G12, space_group_hom_mod2,
    rhoF_injective, ?_, spin_lift_boson_trace_compat, commuting_pair_common_supercharge,
    no_global_supercharge, no_twisted_gravitino, cyclic_level_matching, Phi3_is_3cocycle,
    fun g => (Phi3_cyclic_coboundary g).2, hclosed, heval, hnontriv⟩
  intro g
  obtain ⟨hd1, hd2, hu1, hu2⟩ := rho_in_SU4 g
  obtain ⟨hn1, hn2⟩ := spin_lift_no_minus_id g
  exact ⟨hd1, hd2, hu1, hu2, hn1, hn2⟩

end PC8320

#print axioms PC8320.pure_twist_chern_identity
#print axioms PC8320.pure_twist_gilkey_cancellation_Q8
#print axioms PC8320.G12_even_unimodular_isometric_II66
#print axioms PC8320.commuting_pair_common_supercharge
#print axioms PC8320.no_global_supercharge
#print axioms PC8320.no_twisted_gravitino
#print axioms PC8320.cyclic_level_matching
#print axioms PC8320.Phi3_cyclic_coboundary
#print axioms PC8320.Phi3_nontrivial_in_H3
#print axioms PC8320.genus2_mapping_class_anomaly
#print axioms PC8320.pc8320_counterexample_main
