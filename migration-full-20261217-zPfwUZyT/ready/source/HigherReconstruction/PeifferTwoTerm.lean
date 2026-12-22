import HigherReconstruction.PeifferBridge

/-!
# Two-term comparison, with the two signs of the second component distinguished

We work with pairs in degrees 0 and −1, so Λ ⊕ D[1] is the carrier Λ × D.
A product of two odd elements has degree −2 and is zero in this dg algebra;
it is not the associative Peiffer product on D.

Sign references: Benson–Krause–Schwede (2004), (5.2)–(5.3), and Keller,
Introduction to A-infinity algebras and modules, §§3.4–3.5 (math/9910179).
BKS's homotopy v has d v = μ(F₁,F₁) − F₁ μ. The second component in
Keller's morphism convention is F₂ = −v. The ternary product in the
constructed minimal model is −γ.

This is a finite verification for the specified two-term operations.
It is not a general library of A∞ algebras or a comparison of arbitrary
geometric models.
-/
noncomputable section
namespace HigherReconstruction.TwoTerm

open PeifferLinear FixedPhi PeifferBridge

def parity {U V : Type*} [Neg V] (x : U × V) : U × V := (x.1, -x.2)
def unit {U V : Type*} [One U] [Zero V] : U × V := (1,0)

variable {k A Λ D M C : Type*} [Field k] [Ring A] [Ring Λ]
  [AddCommGroup D] [AddCommGroup M] [CommRing C] [Algebra k A]
  [Algebra k Λ] [Module k D] [Module k M] [Module C M]

section Target
variable (X : Extension k A Λ D)

def μ : (Λ × D) →ₗ[k] (Λ × D) →ₗ[k] (Λ × D) :=
  LinearMap.mk₂ k
    (fun x y => (x.1*y.1, X.act.L x.1 y.2 + X.act.R y.1 x.2))
    (by
      intro x y z
      apply Prod.ext
      · exact add_mul x.1 y.1 z.1
      · simp only [Prod.snd_add, Prod.fst_add, map_add, AddMonoidHom.add_apply]; abel)
    (by
      intro r x y
      apply Prod.ext
      · exact smul_mul_assoc r x.1 y.1
      · simp only [Prod.smul_snd, Prod.smul_fst, X.smul_L, X.R_smul, smul_add])
    (by
      intro x y z
      apply Prod.ext
      · exact mul_add x.1 y.1 z.1
      · simp only [Prod.snd_add, Prod.fst_add, map_add, AddMonoidHom.add_apply]; abel)
    (by
      intro r x y
      apply Prod.ext
      · exact mul_smul_comm r x.1 y.1
      · simp only [Prod.smul_snd, Prod.smul_fst, X.smul_R, X.L_smul, smul_add])

def d : (Λ × D) →ₗ[k] (Λ × D) where
  toFun x := (X.bd x.2, 0)
  map_add' x y := by
    apply Prod.ext
    · exact map_add X.bd x.2 y.2
    · exact (zero_add _).symm
  map_smul' r x := by
    apply Prod.ext
    · exact map_smul X.bd r x.2
    · exact (smul_zero r).symm

theorem μ_apply (x y : Λ × D) :
    μ X x y = (x.1*y.1, X.act.L x.1 y.2 + X.act.R y.1 x.2) := rfl

theorem d_apply (x : Λ × D) : d X x = (X.bd x.2, 0) := rfl

theorem square_zero (u v : D) : μ X (0,u) (0,v) = 0 := by
  rw [μ_apply]
  simp

theorem target_unit (x : Λ × D) : μ X unit x = x ∧ μ X x unit = x := by
  simp [unit, μ_apply, X.leftOne, X.rightOne]

theorem target_assoc (x y z : Λ × D) :
    μ X (μ X x y) z = μ X x (μ X y z) := by
  simp only [μ_apply, mul_assoc, map_add, X.act.ll, X.act.rr, X.act.lr, add_assoc]

theorem d_squared (x : Λ × D) : d X (d X x) = 0 := by
  simp [d_apply]

/-- In the odd–odd component this is exactly the Peiffer relation. -/
theorem leibniz (x y : Λ × D) :
    d X (μ X x y) = μ X (d X x) y + μ X (parity x) (d X y) := by
  apply Prod.ext
  · simp only [μ_apply, d_apply, parity, Prod.fst_add, map_add, X.left, X.right, add_comm]
  · simp only [μ_apply, d_apply, parity, Prod.snd_add, map_zero, map_neg, X.peiffer,
      add_zero, zero_add, add_neg_cancel]

end Target

section Minimal
variable (a : FixedPhi.Actions k C A M)

def product : (A × M) →ₗ[k] (A × M) →ₗ[k] (A × M) :=
  LinearMap.mk₂ k
    (fun x y => (x.1*y.1, a.L x.1 y.2 + a.R x.2 y.1))
    (by
      intro x y z
      apply Prod.ext
      · exact add_mul x.1 y.1 z.1
      · simp only [Prod.snd_add, Prod.fst_add, map_add, LinearMap.add_apply]; abel)
    (by
      intro r x y
      apply Prod.ext
      · exact smul_mul_assoc r x.1 y.1
      · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, LinearMap.smul_apply, smul_add])
    (by
      intro x y z
      apply Prod.ext
      · exact mul_add x.1 y.1 z.1
      · simp only [Prod.snd_add, Prod.fst_add, map_add]; abel)
    (by
      intro r x y
      apply Prod.ext
      · exact mul_smul_comm r x.1 y.1
      · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, smul_add])

theorem product_apply (x y : A × M) :
    product a x y = (x.1*y.1, a.L x.1 y.2 + a.R x.2 y.1) := rfl

theorem source_unit (x : A × M) : product a unit x = x ∧ product a x unit = x := by
  simp [unit, product_apply, a.L_one, a.R_one]

theorem source_assoc (x y z : A × M) :
    product a (product a x y) z = product a x (product a y z) := by
  simp only [product_apply, mul_assoc, map_add, LinearMap.add_apply,
    a.L_mul, a.R_mul, a.LR, add_assoc]

variable [SMulCommClass C k M]

/-- The normalized ternary cycle is extended by zero on all other degrees. -/
def ternary (m : a.cycles) (x y z : A × M) : A × M := (0, m.val x.1 y.1 z.1)

theorem vanishes (m : a.cycles) (x y : A) :
    m.val 0 x y = 0 ∧ m.val x 0 y = 0 ∧ m.val x y 0 = 0 := by
  have h : a.Cycle m.val := m.property
  have h1 := h.add1 0 0 x y
  have h2 := h.add2 x 0 0 y
  have h3 := h.add3 x y 0 0
  rw [add_zero] at h1 h2 h3
  exact ⟨add_left_cancel (h1.symm.trans (add_zero _).symm),
    add_left_cancel (h2.symm.trans (add_zero _).symm),
    add_left_cancel (h3.symm.trans (add_zero _).symm)⟩

theorem ternary_unit (m : a.cycles) (x y : A × M) :
    ternary a m unit x y = 0 ∧ ternary a m x unit y = 0 ∧ ternary a m x y unit = 0 := by
  have h : a.Cycle m.val := m.property
  simp [ternary, unit, h.one1, h.one2, h.one3]

/-- The source relation in arity four, including the Koszul parity. -/
theorem source_four (m : a.cycles) (x y z w : A × M) :
    product a (parity x) (ternary a m y z w)
      - ternary a m (product a x y) z w
      + ternary a m x (product a y z) w
      - ternary a m x y (product a z w)
      + product a (ternary a m x y z) w = 0 := by
  have h : a.Cycle m.val := m.property
  apply Prod.ext
  · simp [product_apply, ternary]
  · simp only [product_apply, ternary, parity, Prod.snd_add, Prod.snd_sub,
      map_zero, LinearMap.zero_apply, add_zero, zero_add]
    exact h.closed x.1 y.1 z.1 w.1

/-- The three arity-five composites vanish separately. -/
theorem source_five (m : a.cycles) (x y z w v : A × M) :
    ternary a m (ternary a m x y z) w v = 0 ∧
    ternary a m (parity x) (ternary a m y z w) v = 0 ∧
    ternary a m (parity x) (parity y) (ternary a m z w v) = 0 := by
  simp only [ternary, parity, (vanishes a m _ _).1, (vanishes a m _ _).2.1,
    (vanishes a m _ _).2.2]
  exact ⟨rfl, rfl, rfl⟩

end Minimal

section Morphism

variable {X : Extension k A Λ D} {s : X.Choice} {a : FixedPhi.Actions k C A M}
  (p : Coefficients X s a) (t : X.Choice)

/-- The degree −1 inclusion in coefficient coordinates. -/
def ι : M →ₗ[k] D := (LinearMap.ker X.bd).subtype.comp p.e.symm.toLinearMap

theorem kernel_ι (u : M) : X.bd (ι p u) = 0 := (p.e.symm u).property

theorem project_ι (u : M) : p.project (ι p u) = u :=
  (p.project_kernel _ (kernel_ι p u)).trans (p.e.apply_symm_apply _)

theorem ι_left (x : A) (u : M) : X.act.L (t.σ x) (ι p u) = ι p (a.L x u) := by
  apply p.injective_kernel
  · rw [X.left, kernel_ι, mul_zero]
  · exact kernel_ι p _
  · rw [(X.kernel_actions t s x _ (kernel_ι p u)).1, p.project_left _ _ (kernel_ι p u),
      project_ι, project_ι]
    rfl

theorem ι_right (x : A) (u : M) : X.act.R (t.σ x) (ι p u) = ι p (a.R u x) := by
  apply p.injective_kernel
  · rw [X.right, kernel_ι, zero_mul]
  · exact kernel_ι p _
  · rw [(X.kernel_actions t s x _ (kernel_ι p u)).2, p.project_right _ _ (kernel_ι p u),
      project_ι, project_ι]
    rfl

def F₁ : A × M →ₗ[k] Λ × D where
  toFun x := (t.σ x.1, ι p x.2)
  map_add' x y := by
    apply Prod.ext
    · exact map_add t.σ x.1 y.1
    · exact map_add (ι p) x.2 y.2
  map_smul' r x := by
    apply Prod.ext
    · exact map_smul t.σ r x.1
    · exact map_smul (ι p) r x.2

/-- BKS's f₂, extended by zero to pairs of nonzero total degree. -/
def homotopy (M : Type*) [AddCommGroup M] [Module k M] :
    (A × M) →ₗ[k] (A × M) →ₗ[k] (Λ × D) :=
  LinearMap.mk₂ k (fun x y => ((0:Λ), t.v x.1 y.1))
    (by intro x x' y; simp only [Prod.fst_add, map_add, LinearMap.add_apply,
      Prod.mk_add_mk, zero_add])
    (by intro r x y; simp only [Prod.smul_fst, map_smul, LinearMap.smul_apply,
      Prod.smul_mk, smul_zero])
    (by intro x y y'; simp only [Prod.fst_add, map_add, Prod.mk_add_mk, zero_add])
    (by intro r x y; simp only [Prod.smul_fst, map_smul, Prod.smul_mk, smul_zero])

/-- Keller's second component is the negative of the preceding homotopy. -/
def F₂ (M : Type*) [AddCommGroup M] [Module k M] :
    (A × M) →ₗ[k] (A × M) →ₗ[k] (Λ × D) := -homotopy t M

theorem F₁_apply (x : A × M) : F₁ p t x = (t.σ x.1, ι p x.2) := rfl

theorem homotopy_apply (x y : A × M) :
    homotopy t M x y = ((0:Λ), t.v x.1 y.1) := rfl

theorem F₂_apply (x y : A × M) : F₂ t M x y = -homotopy t M x y := rfl

theorem F₁_cycle (x : A × M) : d X (F₁ p t x) = 0 := by
  rw [d_apply, F₁_apply]
  simp [kernel_ι]

theorem F₁_unit : F₁ p t unit = unit := by
  simp [F₁_apply, unit, t.unital]

theorem F₂_normal (x : A × M) : F₂ t M unit x = 0 ∧ F₂ t M x unit = 0 := by
  simp [unit, F₂_apply, homotopy_apply, t.normL, t.normR]

/-- Every target cycle has exactly one source representative modulo a
target boundary. This spells out the quasi-isomorphism on the two degrees. -/
theorem unique_cohomology (z : Λ × D) (hz : d X z = 0) :
    ∃! x : A × M, ∃ w : Λ × D, F₁ p t x + d X w = z := by
  have hk : X.bd z.2 = 0 := congrArg Prod.fst hz
  let b : LinearMap.ker X.bd := ⟨z.2, hk⟩
  have hq : X.q (z.1 - t.σ (X.q z.1)) = 0 := by rw [map_sub, t.lift, sub_self]
  obtain ⟨u, hu⟩ := (X.exactAt _).mp hq
  refine ⟨(X.q z.1, p.e b), ⟨(0,u), ?_⟩, ?_⟩
  · apply Prod.ext
    · change t.σ (X.q z.1) + X.bd u = z.1
      rw [hu]; abel
    · change (p.e.symm (p.e b)).val + 0 = z.2
      rw [p.e.symm_apply_apply, add_zero]
  · rintro x ⟨w, hw⟩
    have h₀ : t.σ x.1 + X.bd w.2 = z.1 := congrArg Prod.fst hw
    have h₁ : ι p x.2 + 0 = z.2 := congrArg Prod.snd hw
    apply Prod.ext
    · have him : X.q (X.bd w.2) = 0 := (X.exactAt _).mpr ⟨w.2, rfl⟩
      have h := congrArg X.q h₀
      rw [map_add, t.lift, him, add_zero] at h
      exact h
    · rw [add_zero] at h₁
      have he : p.e.symm x.2 = b := Subtype.ext h₁
      exact (p.e.apply_symm_apply _).symm.trans (congrArg p.e he)

/-- BKS (5.2) on arbitrary pairs. The mixed terms are checked using
equivariance of the kernel identification; they have not been discarded. -/
theorem bks_two (x y : A × M) :
    d X (homotopy t M x y) = μ X (F₁ p t x) (F₁ p t y) - F₁ p t (product a x y) := by
  apply Prod.ext
  · exact t.defect x.1 y.1
  · simp only [d_apply, μ_apply, F₁_apply, product_apply, Prod.snd_sub,
      ι_left, ι_right, map_add, sub_self]

theorem keller_two (x y : A × M) :
    F₁ p t (product a x y) = μ X (F₁ p t x) (F₁ p t y) + d X (F₂ t M x y) := by
  rw [F₂_apply, map_neg, bks_two p t]
  abel

/-- BKS (5.3), before taking cohomology. The parity operator acts
on the entire graded first input. -/
def obstruction (x y z : A × M) : Λ × D :=
  μ X (homotopy t M x y) (F₁ p t z)
    - homotopy t M x (product a y z)
    + homotopy t M (product a x y) z
    - μ X (F₁ p t (parity x)) (homotopy t M y z)

theorem obstruction_formula (x y z : A × M) :
    obstruction p t x y z =
      (0, -gamma X.act t.σ (fun i j => t.v i j) x.1 y.1 z.1) := by
  apply Prod.ext
  · simp [obstruction, μ_apply, homotopy_apply]
  · simp only [obstruction, μ_apply, F₁_apply, homotopy_apply, product_apply, parity,
      gamma, Prod.snd_add, Prod.snd_sub, map_zero, AddMonoidHom.zero_apply, add_zero, zero_add]
    abel

theorem F₁_injective : Function.Injective (F₁ p t) := by
  intro x y h
  apply Prod.ext
  · have e : t.σ x.1 = t.σ y.1 := congrArg Prod.fst h
    exact (t.lift x.1).symm.trans ((congrArg X.q e).trans (t.lift y.1))
  · exact p.e.symm.injective (Subtype.ext (congrArg Prod.snd h))

variable [SMulCommClass C k M]

/-- This choice of the ternary operation is checked below against the
comparison equations, not postulated by a transfer hypothesis. -/
def minimal : a.cycles := -p.cycle t

theorem bks_three (x y z : A × M) :
    F₁ p t (ternary a (minimal p t) x y z) = obstruction p t x y z := by
  rw [obstruction_formula]
  apply Prod.ext
  · exact map_zero t.σ
  · change (p.e.symm (-(p.cycle t).val x.1 y.1 z.1)).val =
      -gamma X.act t.σ (fun i j => t.v i j) x.1 y.1 z.1
    rw [p.cycle_formula, map_neg, p.e.symm_apply_apply]
    rfl

/-- The arity-three morphism equation in Keller's convention. -/
theorem keller_three (x y z : A × M) :
    F₁ p t (ternary a (minimal p t) x y z)
      + F₂ t M (product a x y) z - F₂ t M x (product a y z) =
    μ X (F₁ p t (parity x)) (F₂ t M y z) - μ X (F₂ t M x y) (F₁ p t z) := by
  rw [bks_three]
  simp only [obstruction, F₂_apply, map_neg, LinearMap.neg_apply]
  abel

/-- The terms in the arity-four morphism equation vanish individually. -/
theorem higher_terms (m : a.cycles) (x y z w : A × M) :
    F₂ t M (ternary a m x y z) w = 0 ∧
    F₂ t M (parity x) (ternary a m y z w) = 0 ∧
    μ X (F₂ t M x y) (F₂ t M z w) = 0 := by
  simp only [F₂_apply, homotopy_apply, ternary, parity, map_zero, LinearMap.zero_apply,
    map_neg, LinearMap.neg_apply, square_zero, neg_zero]
  exact ⟨neg_zero, neg_zero, trivial⟩

/-! ## Uniqueness up to a change of lifts -/

/-- A fragment of an arbitrary labeled comparison in Keller's convention.
It does not refer to the multiplication defect, γ, a cohomology class
or a 2-cochain on the coefficient module. F has degree zero and the
specified cohomology labels; G has degree −1. The displayed equations
are in the two-term target itself. -/
structure Comparison (m : a.cycles) where
  F : (A × M) →ₗ[k] (Λ × D)
  G : (A × M) →ₗ[k] (A × M) →ₗ[k] (Λ × D)
  even : ∀ i, (F (i,0)).2 = 0
  label₀ : ∀ i, X.q (F (i,0)).1 = i
  label₁ : ∀ b, F (0,b) = (0, ι p b)
  degree : ∀ x y, G x y = (0,(G (x.1,0) (y.1,0)).2)
  unital : F unit = unit
  normal : ∀ x, G unit x = 0 ∧ G x unit = 0
  two : ∀ x y, F (product a x y) = μ X (F x) (F y) + d X (G x y)
  three : ∀ x y z,
    F (ternary a m x y z) + G (product a x y) z - G x (product a y z) =
    μ X (F (parity x)) (G y z) - μ X (G x y) (F z)

/-- The finite equations have a solution for the explicitly computed model. -/
def canonical : Comparison p (minimal p t) where
  F := F₁ p t
  G := F₂ t M
  even _ := map_zero (ι p)
  label₀ := t.lift
  label₁ b := by simp [F₁_apply]
  degree x y := by
    apply Prod.ext
    · exact neg_zero
    · rfl
  unital := F₁_unit p t
  normal := F₂_normal t
  two := keller_two p t
  three := keller_three p t

namespace Comparison

variable {p} {m : a.cycles} (h : Comparison p m)

def sectionMap : A →ₗ[k] Λ :=
  (LinearMap.fst k Λ D).comp (h.F.comp (LinearMap.inl k A M))

def defectMap : A →ₗ[k] A →ₗ[k] D :=
  -((h.G.compl₁₂ (LinearMap.inl k A M) (LinearMap.inl k A M)).compr₂ (LinearMap.snd k Λ D))

/-- Recover a genuine pair of linear choices from a comparison: degree
zero of F, and the negative degree −1 part of G on even inputs. -/
def extract : X.Choice where
  σ := h.sectionMap
  lift := h.label₀
  unital := congrArg Prod.fst h.unital
  v := h.defectMap
  defect i j := by
    have e : (h.F (i*j,0)).1 =
        (h.F (i,0)).1 * (h.F (j,0)).1 + X.bd (h.G (i,0) (j,0)).2 := by
      have q := congrArg Prod.fst (h.two (i,0) (j,0))
      simpa only [product_apply, μ_apply, d_apply, Prod.fst_add, map_zero,
        LinearMap.zero_apply, zero_add] using q
    change X.bd (-(h.G (i,0) (j,0)).2) =
      (h.F (i,0)).1 * (h.F (j,0)).1 - (h.F (i*j,0)).1
    rw [map_neg, e]
    abel
  normL i := by
    change -(h.G unit (i,0)).2 = 0
    rw [(h.normal (i,0)).1, Prod.snd_zero, neg_zero]
  normR i := by
    change -(h.G (i,0) unit).2 = 0
    rw [(h.normal (i,0)).2, Prod.snd_zero, neg_zero]

theorem recover_unary : h.F = F₁ p h.extract := by
  apply LinearMap.ext
  intro x
  have hx : x = (x.1, (0:M)) + (0,x.2) := by simp
  conv_lhs => rw [hx, map_add, h.label₁]
  change h.F (x.1,0) + (0, ι p x.2) = ((h.F (x.1,0)).1, ι p x.2)
  apply Prod.ext
  · exact add_zero _
  · rw [Prod.snd_add, h.even, zero_add]

theorem recover_binary : h.G = F₂ h.extract M := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  calc
    h.G x y = (0,(h.G (x.1,0) (y.1,0)).2) := h.degree x y
    _ = F₂ h.extract M x y := by
      change ((0:Λ),(h.G (x.1,0) (y.1,0)).2) = -((0:Λ),-(h.G (x.1,0) (y.1,0)).2)
      simp

/-- The given m₃ must agree as an actual cochain with the one from the
recovered choice. This uses injectivity of F₁, not equality in HH³. -/
theorem recover_ternary : m = minimal p h.extract := by
  apply Subtype.ext
  funext i j l
  let x : A × M := (i,0)
  let y : A × M := (j,0)
  let z : A × M := (l,0)
  have e := h.three x y z
  rw [h.recover_unary, h.recover_binary] at e
  have hh := add_right_cancel (sub_left_inj.mp
    (e.trans (keller_three p h.extract x y z).symm))
  exact congrArg Prod.snd (F₁_injective p h.extract hh)

/-- Recover the sign/coboundary input from the two labeled morphism
equations, with zero correction for this lift. -/
def toTransfer : p.Transfer h.extract m where
  negative := true
  binary := 0
  arity3 := by
    have hm : -m.val = (p.cycle h.extract).val := by
      have e := congrArg (fun g : a.cycles => g.val) h.recover_ternary
      change m.val = -(p.cycle h.extract).val at e
      rw [e, neg_neg]
    simp only [if_true, hm, sub_self]
    funext i j l
    simp [d2, FixedPhi.Actions.left, FixedPhi.Actions.right]

include h in
theorem all_choices (u : X.Choice) :
    a.kappa m = -a.kappa (p.cycle u) := by
  have e : a.kappa m = a.kappa (-p.cycle h.extract) :=
    congrArg a.kappa h.recover_ternary
  exact e.trans ((map_neg a.boundaries.mkQ (p.cycle h.extract)).trans
    (congrArg Neg.neg (p.kappa_independent h.extract u)))

end Comparison
end Morphism
end HigherReconstruction.TwoTerm
end

#print axioms HigherReconstruction.TwoTerm.target_assoc
#print axioms HigherReconstruction.TwoTerm.leibniz
#print axioms HigherReconstruction.TwoTerm.source_assoc
#print axioms HigherReconstruction.TwoTerm.source_four
#print axioms HigherReconstruction.TwoTerm.source_five
#print axioms HigherReconstruction.TwoTerm.unique_cohomology
#print axioms HigherReconstruction.TwoTerm.bks_two
#print axioms HigherReconstruction.TwoTerm.obstruction_formula
#print axioms HigherReconstruction.TwoTerm.bks_three
#print axioms HigherReconstruction.TwoTerm.keller_two
#print axioms HigherReconstruction.TwoTerm.keller_three
#print axioms HigherReconstruction.TwoTerm.higher_terms
#print axioms HigherReconstruction.TwoTerm.canonical
#print axioms HigherReconstruction.TwoTerm.Comparison.recover_ternary
#print axioms HigherReconstruction.TwoTerm.Comparison.toTransfer
#print axioms HigherReconstruction.TwoTerm.Comparison.all_choices
