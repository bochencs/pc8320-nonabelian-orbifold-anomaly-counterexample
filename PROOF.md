# PC-008320. A lift of the dicyclic action with nonzero anomaly

## Scope and correction

The sector conditions do not force the anomaly to vanish. This construction
changes the shift and specifies the action on every lattice vertex.
The shift-free cancellation claim of the earlier draft is withdrawn.
An identity for the eta invariants of the tangent and spin representations
cannot, by itself, compute the anomaly of a lifted lattice action. In
particular the earlier two independent half-shifts cancel the nonzero
contribution computed below for this lift.

Use the dicyclic group
$$
 G=\langle r,s\mid r^{12}=1,\ s^2=r^6,\ sr=r^{-1}s\rangle .
$$
Write $g=r^u s^v$, $0\le u<12$, $v=0,1$. The two parities $x=u\bmod2$
and $y=v$ are homomorphisms to $\mathbb F_2$. Use the product of a
base circle, the diagonal $A_1$ lattice theory and the diagonal $D_4$
lattice theory. For a root lattice $Q$, diagonal gluing means
$p_L,p_R\in Q^*$ and $p_L-p_R\in Q$. The Lorentzian pairing is right
minus left. These factors form an even unimodular lattice of signature
$(6,6)$. For the glued factors, evenness follows from
$p_L=p_R+q$ with $q\in Q$. Unimodularity follows because the gluing
index over $Q\oplus Q$ is $|Q^*/Q|$.

This uses the first supercharge representation in Fraiman, Larotonda
and Tartaglia, *Non-abelian asymmetric orbifolds with vanishing one-loop
vacuum energy*, §5, subsection on $Dic_{24}$. The choice of signs on the
enhanced lattice and the anomaly calculation will be explicit.

## 1. The base circle and the $A_1$ lift

On either circle use weights
$(p_L,p_R)=((m-w)/\sqrt2,(m+w)/\sqrt2)$ and cocycle
$\epsilon((m,w),(m',w'))=(-1)^{mw'}$.
On the base take the **same** null half-shift for both generators,
multiplying the vertex of weight $(m,w)$ by $(-1)^w$. Equivalently
$V(g)=((x(g)+y(g))\bmod 2)e_m/2$.
This acts through an ordinary geometric translation after interchanging
momentum and winding. Its anomaly vanishes, also directly from
$\langle e_m,e_m\rangle=0$ and the absence of any second shift.

On $A_1$, let $r$ be the identity and put
$$
 s|m,w\rangle=(-1)^{mw}|-w,-m\rangle.
$$
This fixes $p_L$ and negates $p_R$. The quotient of the two cocycles
before and after the isometry is $(-1)^{mw'+m'w}$, precisely the
coboundary of the sign. Applying $s$ twice gives one. In particular
the fixed left root $(m,w)=(1,-1)$ has sign $-1$.

For later use the $A_1$ action is conjugate to a vector-like action.
The level-one $SU(2)_L\times SU(2)_R$ zero modes act on the glued
theory, with the diagonal center in the kernel. On the left the Cartan
current is fixed and both root currents change sign. On the right the
Cartan changes sign and the two root currents are exchanged up to signs.
Both adjoint actions are rotations by $\pi$. Pick their $SU(2)$ lifts.
The resulting operation and $s$ agree on all root currents and so can
differ only by a scalar on each of the two irreducible product modules.
It is one on the vacuum module and $\pm1$ on the other, by the square
of the action or by fusion. A single chiral center accounts for this
choice. All lifts of a rotation by $\pi$ have trace zero, so the two
$SU(2)$ elements are conjugate, for either sign. After conjugating
the chiral factors separately, the pair can be taken to be equal
Cartan elements. On lattice states this gives one of the ordinary
order-two null shifts $(-1)^m$ or $(-1)^w$. Thus the $A_1$ bosons
contribute zero. Their physical RNS partner is counted in Section 4.

## 2. Every $D_4$ vertex and its cocycle

Concatenate the four left coordinates followed by the four right ones.
Write $D_8=\{m\in\mathbb Z^8:\sum m_i\ \text{even}\}$,
$a=\tfrac12(1,\ldots,1)$ and $\mathbf1=2a$. The glued lattice equals
$D_8\sqcup(a+D_8)$, with the Lorentzian pairing above. Indeed the
four coordinates on either side are all integral or all half-integral,
and the two sides have the same parity after subtracting the common
half-vector if present.

For integer vectors define $B(m,n)=\sum_{i>j}m_i n_j$.
Choose symbols $Z^m$ for $m\in D_8$ and one further symbol $H$ with
$$
 Z^m Z^n=(-1)^{B(m,n)}Z^{m+n},\qquad
 H Z^m=(-1)^{\langle a,m\rangle} Z^m H,\qquad H^2=Z^{\mathbf1}.
 \tag{1}
$$
Here $\langle a,m\rangle$ is integral. The latter character squares to
one, fixes $Z^{\mathbf1}$ and $Z^{\mathbf1}$ commutes with every $Z^m$.
These facts make (1) associative, with normal forms $\pm Z^mH^\nu$,
$\nu=0,1$. The commutator of two integer symbols is
$(-1)^{\langle m,n\rangle}$ since their coordinate sums are even.
The other commutators are the required ones by construction. This
gives an explicit lattice cocycle in the section $Z^{m}H^\nu$ for
momentum $m+\nu a$.

The following table acts on source coordinates. A row describes
$A e_i=\delta_i e_{\sigma i}$ with $\delta_i=-1$ on $J$ and $+1$
elsewhere. The last column gives extra phases $t_i=-1$ on the
indicated set and $+1$ elsewhere. Coordinates in each four-dimensional
block are numbered from 1.

| Generator and block | $\sigma$ | $J$ | $\{i:t_i=-1\}$ |
|---|---|---|---|
| $r,L$ | $(12)(34)$ | $2,4$ | empty |
| $s,L$ | $(13)(24)$ | $2,3$ | empty |
| $r,R$ | $(243)$ | empty | empty |
| $s,R$ | $(34)$ | $1,2,3,4$ | $1$ |

Thus the left point action is left multiplication by $i,j$ on
quaternions in the basis $1,i,j,k$. The right action is a three-cycle
and minus a transposition. These are the prescribed $D_4$ actions. Each signed permutation has an even
number of sign changes, so each belongs to the Weyl group and acts
trivially on the discriminant group. In particular it preserves gluing.

Combine the two block rows of the generator and put
$$
 b=Aa-a,\qquad
 d_A(m)=\sum_{i<j,\ \sigma i>\sigma j}m_i m_j+
                       \sum_{t_i=-1}m_i.
$$
On the group algebra let
$$
 Z^m\longmapsto(-1)^{d_A(m)} Z^{Am},\qquad H\longmapsto Z^bH .
 \tag{2}
$$
In particular the sign on the momentum state $m+\nu a$ is
$$
 u_A(m+\nu a)=(-1)^{d_A(m)+\nu B(Am,b)} .
 \tag{3}
$$
For $r^u s^v$ apply the generator formulas successively, starting
with $s^v$. The oscillator modes transform by the indicated isometries.
Together with the two circle formulas this gives all state phases.

To check (2) on the integer sublattice temporarily allow all eight
integer generators $Z_i$ with $Z_iZ_j=-Z_jZ_i$ for $i\ne j$.
Substitution $Z_i\mapsto t_i Z_{\sigma i}^{\delta_i}$ is an automorphism.
Putting the powers back in increasing order gives precisely $d_A$.
Conjugating $Z^{Am}$ by $Z^bH$ gives the correct sign because
$\langle b+a,Am\rangle=\langle a,m\rangle$.
Finally
$$
 (Z^bH)^2=(-1)^{\langle a,b\rangle+B(b,b)} Z^{2b+\mathbf1}.
$$
The omitted cross term $B(2b,\mathbf1)$ is even. Each $J$ has even
size, so $\langle a,b\rangle\equiv |J|/2\equiv\binom{|J|}{2}\pmod 2$.
The sign is positive, as is $(-1)^{d_A(\mathbf1)}$ by the table.
This proves compatibility with the vertex cocycles on both cosets.
For example the right root $(0_L,e_3-e_4)$ is fixed by $s$, since the
right action is minus the transposition. The inversion of the two
nonzero entries gives sign $-1$ in (3). As on the fixed $A_1$ root,
rephasing the vertex cannot change this sign.

On the temporary generators the dicyclic relations follow directly
from the signed substitutions. On $H$, iteration of (2) gives the
following table. Entries in the middle column give the indices of
$-1$ in the integer exponent of the output $Z^mH$, with zeros elsewhere.

| Word acting on $H$ | Indices | Sign |
|---|---|---|
| $r^{12}$ | empty | $+$ |
| $s^2$, $r^6$ | $1,2,3,4$ | $-$ |
| $sr$, $r^{11}s$ | $3,4,5,6,7,8$ | $+$ |

This proves the relations on the entire lattice theory, including both
spinor cosets of $D_4$. The original verification of lattice isometries
alone would not have sufficed for this step.

## 3. Identifying the enhanced group action

The diagonal $D_4$ theory carries level-one $\mathrm{Spin}(8)$ current
algebras on the two sides. We identify precisely which enhanced symmetry
acts in (2). Use four auxiliary complex fermions on each side. These
realize the lattice current algebra and are distinct from the physical
RNS fields. Write $X_i,Y_i$ for their real and imaginary parts.
The eight-dimensional orthogonal action on each side is
$$
 X_i\mapsto t_i X_{\sigma i},\qquad
 Y_i\mapsto t_i\delta_i Y_{\sigma i}.
 \tag{4}
$$
In particular the corresponding complex fermion is sent to $t_i$
times itself at the permuted index, or to its conjugate for $i\in J$.
The bilinear Cartan currents then give the prescribed point action.

Here are details to fix the lift and possible central signs.
Use zero-mode Clifford generators $\gamma_i$ for the $Y_i$,
$\gamma_i^2=1$. Write $\gamma_{ij}=\gamma_i\gamma_j$ and similarly
for longer ordered lists. Write $T e_i=t_i e_{\sigma i}$.
All four $T$'s have determinant one. Their actions on the exterior
algebra of four complex zero modes give the usual $SU(4)$ lifts
$\Gamma(T)$, with
$\Gamma(T)\gamma_i\Gamma(T)^{-1}=t_i\gamma_{\sigma i}$.
A lift of (4) is
$$
 U=\Gamma(T)\prod_{i\in J}^{\nearrow}\gamma_i.
$$
The product changes the signs of exactly those $Y$ coordinates because
$|J|$ is even. On the left, with $R=U_r,\ S=U_s$,
$$
 R^2=S^2=-\gamma_{1234},\qquad
 RS=\Gamma(T_rT_s)(-\gamma_{34}),\qquad
 SR=\Gamma(T_rT_s)(-\gamma_{12}).
$$
Hence $R^4=1$ and $SR=R^{-1}S$. On the right
$\gamma_{1234}$ commutes with both $\Gamma(T)$, has square one, and
only occurs in $S$. Thus $R^3=S^2=1$ and $SRS^{-1}=R^{-1}$.
These are genuine homomorphisms to the two spin groups.

To see that this is the lift relevant to (2), one can work first on
the integral-charge sectors. In the free-fermion construction a weight
of integral entries $m_i$ is obtained from the Neveu–Schwarz vacuum
by filling $|m_i|$ consecutive modes of charge $\operatorname{sgn}m_i$
in each species, in increasing species order. Equivalently the charge
operators are the ordered $Z_i$, with the signs in (1). This follows
by bosonizing each complex fermion as the two vertices $Z_i^{\pm1}$
of charges $\pm1$ with anticommuting Klein factors at distinct indices.
Equation (4) therefore acts as the substitution preceding (3) on
integer charges, including the paired vector modules. The even
fermion currents at charges $\pm e_i\pm e_j$ generate the level-one
$D_4$ algebra. Their zero modes integrate on all four level-one
modules and act by automorphisms of the glued theory, by the current
Ward identity.

The choice of lattice section on the other coset can be made as in
(1). With the integer symbols fixed, choose the phase of a vertex of
weight $a$ so its square has leading coefficient $Z^{\mathbf1}$.
Locality fixes its commutation with the integer symbols and gives
(1). Comparing the enhanced action and (2) now leaves a character
trivial on $D_8$, since both preserve products and have the same effect
on the oscillator currents. The remaining character is at most the
sign on the half-integral coset. The kernel element $-1$ of one
$\mathrm{Spin}(8)\to SO(8)$ acts by just that sign, trivially on the
vacuum and vector modules and negatively on both spinor modules.
Changing the lift of either generator by this central sign preserves
all three dicyclic relations.

One can fix this sign explicitly. Take $\gamma_i=i(c_i^\dagger-c_i)$
for modes ordered as in Section 2. The all-positive Ramond weight $a$
has all eight modes occupied. On this state $H$, the operator $Z^m$
for $m_i\in\{0,-1\}$ of even sum acts by the product of annihilators
in increasing order over the negative coordinates. Thus the ratio
of the two-sided Clifford action on $H$ to $Z^bH$ in (2) is
$$
 (-i)^{|J|}\Big(\prod_{i\in J} t_i\Big)
 \operatorname{sgn}\big(\text{sorting }\sigma(J)\big),
$$
with $J$ in increasing source order across the two blocks. The
three factors come from the annihilators, their signed permutation,
and restoring their order. The filled state's determinant factor
is one on each side. This gives $-1$ for $r$ and $+1$ for $s$.
Accordingly we multiply the left enhanced $R$ by the kernel element
$-1$ and keep all other generators unchanged. This applies the
character $(-1)^x$ to that spin lift and realizes (2) exactly.
There is no independent unidentified action on the glued sectors.

## 4. Supercharges and level matching

On the physical internal RNS fermions the actions are the six-dimensional
point rotations $\theta_L,\theta_R$ from the base, $A_1$ and the table.
Put $\omega=e^{2\pi i/3}$, $D=\mathrm{diag}(\omega,\omega^{-1})$,
$F=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$,
$J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
Use the original spin representations
$$
 \rho_L(r)=\mathrm{diag}(1,1,i,-i),\qquad
 \rho_L(s)=(-I_2)\oplus J,\qquad
 \rho_R(r)=D\oplus D,\qquad \rho_R(s)=F\oplus F.
$$
Both are $SU(4)$ homomorphisms by the displayed matrices. Each
exterior square gives the corresponding complexified point rotation.
On the left it is two trivial characters and two copies of the
quaternion doublet. The sign twist of that doublet is equivalent to
it by conjugation. On the right it is one trivial character, three
sign characters and the two-dimensional standard representation of
$S_3$. The real orthogonal identifications can be made orientation
preserving using a fixed line on each side. Neither image contains
$-I_4$. The two kernels are $\langle r^4\rangle$ and
$\langle r^3\rangle$ respectively and intersect trivially.
Thus only the combined action is faithful, and the required spin
extensions split. The Cartan Heisenberg currents
and their physical fermion partners transform by the same point matrices.
Consequently the left and right worldsheet supercurrents are preserved.

The subgroup $\langle r\rangle$ fixes two left supercharges.
The centralizer of $r^u s$ is its own cyclic subgroup of order four
and fixes the right vector $(\omega^u,1,0,0)$. This covers all commuting
pairs. No global supercharge survives, since $r$ leaves only the first
two left coordinates and $s$ negates both. The supercharges carry zero
lattice momentum. The new signs preserve them whenever the indicated
spin action does. In each commuting sector the fermionic spin sum
vanishes by the quartic theta identity, independently of the bosonic
factor.

For level matching use the actual symmetry elements on the bosonic
theories. Any individual element of the enhanced spin group is conjugate
to a Cartan element. This conjugation is used to compute conformal weights
in the bosonic factor only. It preserves its stress tensor.
If the angles in turns are $v$, then $Nv$ belongs to the root lattice
for an order dividing $N$ in the simply connected group. In a twisted
sector the charges shift by $v$. This follows either by spectral flow
or by Poisson summation of the twined lattice sum. The linear terms in
$N$ times the conformal spin are integral since the original charges
are weights. The constant contribution on one chiral side is
$N\|v\|^2/2$ modulo integers. The same computation for the complexified
planes of the physical free fermions applies in both spin sectors.
Their charges are integral or half-integral with a common half shift,
and $Nv$ has even coordinate sum by the spin lift. Equivalently in
light-cone gauge the GSO-selected untwisted chiral fermion weights
have conformal weight $1/2$ modulo integers on either side. The
untwisted left-right difference is integral. The base and $A_1$
bosonic actions are null shifts up to conjugacy, and hence add zero.

For clarity, the four complex light-cone fermions include one
untwisted plane. In the order $0,\mathrm v,\mathrm s,\mathrm c$ of
the four $D_4$ weight cosets, Poisson summation gives the matrix
$$
 \tfrac12\begin{pmatrix}
 1&1&1&1\\1&1&-1&-1\\1&-1&1&-1\\1&-1&-1&1
 \end{pmatrix}.
$$
The two chiral GSO combinations $\mathrm v-\mathrm s$ and
$\mathrm v-\mathrm c$ are eigenvectors of eigenvalue one.
Insertion of a temporal Cartan character produces a common spatial
charge shift on transforming the lattice sums. Keeping independent
Cartan variables distinguishes the weights even if the unrefined
supertrace vanishes. Each of the three selected unshifted cosets
has squared norm one modulo two. Since $Nv$ belongs to the root
lattice, its pairing with every unshifted weight is integral.

For a nonidentity image of order $n$ on the indicated side, the table
gives the squared angle norms of the eight enhanced real fermions
representing $D_4$ and the six physical RNS fermions. The identity vector image
has both entries zero for the reference lifts. The possible extra
central signs are treated below.

| Image | $n$ | $D_4$ norm squared | RNS norm squared | $n$ times their sum divided by two |
|---|---:|---:|---:|---:|
| Left, noncentral quaternion | 4 | $3/8$ | $1/8$ | 1 |
| Left, central quaternion $-1$ | 2 | $1/2$ | $1/2$ | 1 |
| Right, transposition | 2 | $1/2$ | $1/2$ | 1 |
| Right, three-cycle | 3 | $2/9$ | $4/9$ | 1 |

Indeed the left eight real coordinates form the regular real
representation of $Q_8$. Its $X$ part permutes four coordinates through
$Q_8/\{\pm1\}$ and its $Y$ part is quaternion multiplication. An
order-four element has angles $0,1/2,1/4,\pm1/4$ up to signs.
The physical left representation has two quarter-turns and one fixed
plane. The central element has four negative eigenvalues in each
representation. On the right a transposition also has four negative
eigenvalues in each. A three-cycle has two third-turns in (4) and
one third-turn on physical fermions. Use $-2/3$ in place of $1/3$
for the latter to give the order-three spin lift. Orientations do not
affect the norms. Shifting an angle by an integer to select another
allowed lift changes $N\|v\|^2/2$ by an integer for even $N$.
For odd $N$ the order condition fixes the lift modulo root shifts.
In particular the left adjustment $(-1)^x$ in Section 3 is trivial
on all odd-order elements, and the order-three subgroup
$\langle r^4\rangle$ is unaffected.

Since the full order $N$ is a multiple of the indicated vector orders,
every cyclic level-matching condition follows. The computation uses
the current-algebra angles of the lattice lift, including phases invisible
in the six-dimensional point matrices.

## 5. The total phase

Here is the anomaly input and why it applies to this lift. A chiral
$\mathrm{Spin}(n)$ current at level one has anomaly
$\lambda=p_1/2$ of its defining real vector bundle, up to the common
choice of chirality sign. For the present application one can identify
the normalization without using a general formula for lattice twists.
The auxiliary real free fermions have the same bilinear currents,
including the double pole of their operator product, as the $D_4$
level-one lattice algebra. On a Cartan subgroup each real two-plane
has one unit-charge complex fermion, with anomaly polynomial
$c_1^2/2$. Their sum is $p_1/2$. The Ward identity fixes this local
anomaly from the same current double pole in the lattice theory.
There is no further flat pure-gauge anomaly for this simply connected
current group, since $B\mathrm{Spin}(n)$ is 3-connected for $n=6,8$
and $\Omega_3^{\rm Spin}(\mathrm{pt})=0$. The same argument applies to
a product of these groups. Projecting on the GSO sectors preserves
the physical bilinear currents and their level. The physical spin lifts
commute with the projection, and the same connected-group argument
excludes an extra flat term after projection. Even keeping the GSO
parity background, the smash product of this 3-connected classifying
space with a connected parity classifying space has no cells below
dimension five except the basepoint, in suitable CW models. Its
reduced spin bordism in degree three therefore vanishes. There is
no mixed flat contribution of this kind. The computation uses
current symmetries of the matter factors before restriction to the
finite group. Only that subgroup must preserve the supercurrent.
The ghosts have trivial $G$ action.

Thus one may compute the finite-group anomaly by pulling back these
level-one classes **along the actual
spin homomorphisms**. This also explains why the sign is the same
for $D_4$ and the physical fermions of the same chirality. Their
chiral current levels add. One may equivalently compute the physical
sector in spinor variables. For the spin lift on a complex rank-four
bundle $E$ with $c_1=0$, the six-vector complexification is
$\Lambda^2 E$ and
$\mathrm{ch}_2(\Lambda^2 E)=2\mathrm{ch}_2(E)$ by summing the
squared pairwise sums of Chern roots. Hence its real half-index is
the same gauge class as the complex spinor index. This equality
concerns the physical six-vector and spinor descriptions only. The
eight real components in (4) account separately for the $D_4$ bosons.

Equivalently, after subtracting the purely gravitational term,
write $\bar\eta(D)=(\eta_{\rm spectral}(D)+\dim\ker D)/2$ for the
reduced APS eta invariant. Evaluate a real representation $V$ by
$$
 A(V)=\tfrac12\big(\bar\eta(D_{V_{\mathbb C}})
                    -\dim_{\mathbb R}(V)\bar\eta(D)\big)
       \quad\bmod 1 .
$$
The outer factor of one half implements the real-fermion normalization.
The APS index formula
gives this prescription because $\mathrm{ch}_2(V_{\mathbb C})=p_1(V)$
and the index coupled to a real bundle in dimension four is even by
quaternionic symmetry, including the APS boundary condition. These
observations identify the anomaly with an ordinary integral
degree-four class of $BG$, or a class in $H^3(G;\mathbb R/\mathbb Z)$
for finite $G$. In particular there is no undetermined spin refinement
in this computation.

Embed $K=Q_8=\langle r^3,s\rangle\subset G$ and let
$X=S^3/K$ use its defining $SU(2)$ embedding $\kappa$ and induced
spin structure. Gilkey's spherical-space-form formula, with dimension
subtracted, reads in the chosen orientation
$$
 A(V)=\frac{1}{16}\sum_{h\in K-\{1\}}
 \frac{\operatorname{tr}_V(h)-\dim V}{\det(1-\kappa(h))}.
 \tag{5}
$$
The denominator is four at the center $-1$ and two at the other
six elements. The signs of the two chiralities are opposite.

* On the left the eight-dimensional $D_4$ representation is regular.
  Thus $A(D_{4,L})=(-8/4-6\cdot8/2)/16=-13/8$.
  The physical representation is two trivial lines and the real
  quaternion representation, so $A(\theta_L)=(-8/4-6\cdot4/2)/16=-7/8$.
* On the right the restriction factors through $y$. Each of the
  enhanced and physical representations contains four negative lines
  under $s$ and the rest are trivial on $K$. Thus both contributions
  equal $(-4\cdot8/2)/16=-1$.
* The base and the $A_1$ bosons contribute zero, by Section 1.
  All remaining fields with trivial action cancel in the dimension
  subtraction.

The total value in $\mathbb R/\mathbb Z$ is therefore
$$
 -13/8-7/8-(-1-1)=-1/2=1/2,\qquad
 \exp(2\pi i A(X))=-1.
$$
There is a direct cohomological check of the relative sign and the
order, independent of the spherical-space-form normalization.
Let $u=c_2(\kappa)$. It generates $H^4(BK;\mathbb Z)=\mathbb Z/8$,
by the sphere-bundle computation in Section 6 since it is the Euler
class of the real quaternion line. With $\kappa_{\mathbb R}$ denoting
the underlying real four-dimensional representation,
$$
 D_{4,L}|_K=\mathbf1\oplus\operatorname{Ad}\kappa\oplus\kappa_{\mathbb R},
 \qquad \theta_L|_K=2\mathbf1\oplus\kappa_{\mathbb R} .
$$
The first identity follows by decomposing the regular representation
of $K/\{\pm1\}$ into its four real characters. The $SU(2)$ weights give
$\lambda(\kappa_{\mathbb R})=-u$ and
$\lambda(\operatorname{Ad}\kappa)=-2u$.
In detail the two Chern roots of $\kappa$ are $t,-t$, and a real
rotation plane with angle weight $k$ contributes $k^2t^2/2$.
The real quaternion line has two such planes of weight one, and
the adjoint has one of weight two. On the right both representations
restrict to four sign lines plus trivial summands. These four lines
form a real quaternion line via the central order-two subgroup of
$SU(2)$. The two right classes therefore add to zero since they
come from twice a class on $B\mathbb Z_2$.

These computations of $\lambda$ are independent of the chosen spin
lifts. Indeed on $B\mathrm{Spin}(n)\times B\mathbb Z_2$, in degree
four the two factor restrictions detect every class by 3-connectivity
of the first factor. Under multiplication by the central kernel
$\{\pm1\}$ the extra restriction of $\lambda$ is zero. The kernel
generator is represented by a full turn in one real plane, obtained
on the order-two subgroup of a circle with angle weight two.
Its $\lambda$ coefficient $2^2/2=2$ vanishes modulo two.
Hence changing a lift by a sign character does not alter the class.
The net restriction is $-4u$, of order exactly two.

This already answers the question. With the earlier independent
momentum and winding half-shifts the base would add $1/2$ on this
same space, giving the trivial phase. In particular the base shift
cannot simply be retained from the earlier proposal.

## 6. Identifying the class and a genus-two test

For a more explicit identification set
$$
 \Phi(g,h,k)=\tfrac12 x(g)y(h)y(k)\quad \pmod1 .
$$
This is the coefficient image of $x\smile y\smile y$. Its restriction
to $K$ is nonzero. Indeed put $A=r^3,\ B=r^6s,\ C=r^9s$. Since
$AB=C,\ BC=A,\ CA=B$, the three cyclic permutations of $[A|B|C]$
sum to a closed normalized bar cycle. The three values of $\Phi$ sum
to $1/2$. The class has order two. Also
$H^4(BK;\mathbb Z)=\mathbb Z/8$. For example the unit sphere bundle
of the quaternion representation over $BK$ has total space homotopy
equivalent to $X$. The map from $H^3(X;\mathbb Z)$ to $H^0(BK;\mathbb Z)$
in its Gysin sequence is integration on the fiber, hence multiplication
by eight from the degree of $S^3\to X$. The next target after
$H^4(BK;\mathbb Z)$ is zero. Thus $H_3(BK;\mathbb Z)$ is cyclic of
order eight by finite-group duality. The image of $[X]$ generates
it, since the homology Serre spectral sequence of the same fibration
has no nonzero differential entering or leaving $(3,0)$.

It follows from (5) that our class and $\Phi$ agree on $K$, being the
unique element of order two there. Both vanish on the Sylow three-group
$\langle r^4\rangle$. For the anomaly this follows also directly by
restricting $p_1/2$ to its Cartan weights, where the coefficient is the
sum of squared integer weights divided by two modulo three, namely
$(1+1+4)/2=3$. Restriction to these two Sylow subgroups is jointly
injective, by transfer with coprime indices three and eight. Hence
the total anomaly class is $\Phi$. Its cyclic restrictions vanish.
If either parity vanishes this is immediate. Otherwise the cyclic
group has order four and the degree-one parity lifts to a
$\mathbb Z/4$ character, so its mod-two square vanishes by the
Bockstein identity.

This also verifies the contribution of the old base shifts used in
the comparison above. The two circle currents for momentum and winding
have mixed integral anomaly $c_m c_w$ by subtracting the left and right
quadratic forms on the hyperbolic lattice. On the half-shift subgroup
the two classes are integral Bocksteins $\beta x,\beta y$. Their
product corresponds to $\tfrac12 x\smile(\beta y\bmod2)$, which
is exactly $\Phi$ because $\beta y\bmod 2=y^2$.

For a genus-two surface take disjoint nonseparating $a_1,a_2$ in a
symplectic system $(a_i,b_i)$, and a third curve $c$ made by a band
sum, disjoint from both, with homology $a_1+a_2$. Use the flat bundle
with holonomies $r^3,s$ on $a_1,a_2$ and identity on both $b_i$.
The holonomies of $a_1,a_2,c$ all square to the central $-1$ in $K$.
For the last claim it suffices that the two parities on $c$ are
$(1,1)$. With a basepoint outside the twisting annuli let
$$
 \varphi=T_c^2 T_{a_1}^{-2}T_{a_2}^{-2}.
$$
Each crossing inserts the square or inverse square of a conjugate
holonomy, in either case the same central $-1$. The combined factor
is one on every loop since $[c]+[a_1]+[a_2]=0$ modulo two. Thus the
surface representation extends to the mapping torus with identity
time holonomy. The homology transformation fixes the $a_i$ and sends
$b_1\mapsto b_1+2a_2,\ b_2\mapsto b_2+2a_1$ up to reversing the
twist convention. It is trivial modulo two, so preserves all surface
spin structures.

To evaluate the phase, use the integral lift $Y$ of $y$ on the fiber
with $Y(a_2)=1$ and its other periods zero. Then
$\varphi^*Y-Y=\pm2b_1^*$, where $b_1^*$ has period one on $b_1$
and zero on the other basis cycles. On the mapping torus
$\beta y$ is the image of $\pm b_1^*$ under the connecting map
$H^1(\Sigma;\mathbb Z)/(\varphi^*-1)\to H^2(M_\varphi;\mathbb Z)$
of the Wang sequence. Indeed in the mapping-cone cochains one lifts
the mod-two cocycle to $Y$ on the fiber. Its differential across the
seam is $\varphi^*Y-Y$, up to a fiber coboundary, and division by two
gives this connecting class. More explicitly, a seam cochain $L$
lifting the mod-two gluing cochain changes the representative to
$(\varphi^*Y-Y-dL)/2$. This is integral and has the same periods
as $(\varphi^*Y-Y)/2$. Pairing its reduction modulo two with $x$
therefore gives
$$
 \langle x\smile y^2,[M_\varphi]\rangle
 =\langle x|_\Sigma\smile b_1^*,[\Sigma]\rangle=1\pmod 2.
$$
The middle equality follows by integration over the seam, or the
module property of the connecting map and restriction to the fiber.
An independent check uses the torsion linking form. The monodromy
on homology gives $\operatorname{Tor}H_1(M_\varphi;\mathbb Z)$
generated by $a_1,a_2$, each of order two. A cylinder swept by $b_2$
has boundary homologous to $\pm2a_1$ in the starting fiber. Correct
that boundary by a two-chain in the same fiber. Intersection with
$a_j$ in another fiber gives $\pm b_2\cdot a_j$. Using also the cylinder
of $b_1$, the linking matrix modulo integers is
$$
 \begin{pmatrix}0&1/2\\1/2&0\end{pmatrix}.
$$
Lifting $y$ to an integral cochain and evaluating half its coboundary
on a chain bounding a multiple of a torsion cycle $t$ gives
$\operatorname{link}(\mathrm{PD}(\beta y),t)=y(t)/2\bmod1$.
Hence $\mathrm{PD}(\beta y)=a_1$, and $x(a_1)=1$ confirms the pairing.

The full mapping-torus phase is $-1$. This conclusion concerns the
anomaly line. It does not assert a nonzero genus-two vacuum amplitude
or a sign change of the revised base-circle theta series.

## Limits of the claim

The question asks for the supercharges fixed by the group representation
and by commuting pairs, spin compatibility, cyclic level matching and
the anomaly. All are checked above. A statement about the spectrum of
a fully gauged anomalous orbifold, including the absence of every possible
twisted-sector massless gravitino, is not used. The earlier general
pure-twist theorem, the old independent shifts, and a genus-two argument
based solely on the old circle partition function should be omitted.

## References

1. Bernardo Fraiman, Vittorio Larotonda, and Michelangelo Tartaglia, *Non-abelian asymmetric orbifolds with vanishing one-loop vacuum energy*, arXiv:2607.15349 (2026), https://arxiv.org/abs/2607.15349
2. Vittorio Larotonda, Miguel Montero, and Michelangelo Tartaglia, *Asymmetric orbifolds with vanishing one-loop vacuum energy*, arXiv:2602.07113 (2026), https://arxiv.org/abs/2602.07113
3. Michelangelo Tartaglia, *Modular invariance and Dai–Freed anomalies of Type II asymmetric orbifolds*, arXiv:2612.19257 (2026), https://arxiv.org/abs/2612.19257
4. Xianzhe Dai and Daniel S. Freed, *$\eta$-invariants and determinant lines*, J. Math. Phys. 35(10), 5155–5194 (1994), DOI: 10.1063/1.530747
5. Peter B. Gilkey, *The eta invariant and secondary characteristic classes of locally flat bundles*, Teubner-Texte zur Mathematik 70, 49–87 (1984).
