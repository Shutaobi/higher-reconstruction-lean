import HigherReconstruction.HHAngularCFAugment
/-! The signed quadratic identity as an *unordered* two-block sum with
U₀ present. This is the polarized convention: Q₂ on the invariant
two-letter tensor gives one shifted bracket, hence an ordered sum of
those brackets counts both representatives. The dictionary below never
silently drops this multiplicity. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset

open Ordinary

def Equation (o : Weight.Labels I) (U : Grid.Table P) : Prop :=
  ∀ {n : ℕ} (j : Fin n → Key I), (∀ i,0 ≤ (j i).r) → ∀ i : Fin n,
    Equal (unordered U j i) (source U o j)

def OrderedEquation (o : Weight.Labels I) (U : Grid.Table P) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (j : Fin n → Key I), (∀ i,0 ≤ (j i).r) →
    Equal ((2:k)⁻¹ • ∑ s,ordered U j s) (source U o j)

theorem equation_iff (o : Weight.Labels I) (U : Grid.Table P) :
    Equation o U ↔ OrderedEquation o U := by
  constructor
  · intro a n hn j e
    rw [polarization U j ⟨0,hn⟩]
    exact a j e _
  intro a n j e i
  rw [← polarization U j i]
  exact a (Nat.zero_le i.val |>.trans_lt i.isLt) j e

theorem augment_source (U : Grid.Table P) (o : Weight.Labels I) (j : Fin n → Key I) :
    source (augment U) o j = sourceBoundary U o j := by
  rw [← source_eq]
  simp [source,augment]

theorem equation_at (o : Weight.Labels I) (U : Grid.Table P) (h : U [] = 0) :
    Equation o (augment U) ↔
      ∀ {n : ℕ} (j : Fin n → Key I), (∀ i,0 ≤ (j i).r) →
        Equal (Grid.LHS U j) (sourceBoundary U o j) := by
  constructor
  · intro e n j s
    by_cases hn : n = 0
    · subst n
      rw [zero_arity U h]
      exact fun _ _ => rfl
    rw [← absorb U h j ⟨0,Nat.pos_of_ne_zero hn⟩,← augment_source]
    exact e j s _
  intro e n j s i
  rw [absorb U h,augment_source]
  exact e j s

/-- A zero in the empty slot indicates a pointed array; the geometric
augmentation is supplied by [augment], never by a hidden unary term. -/
def pointed (U : Grid.Table P) : Grid.Table P := fun js => if js = [] then 0 else U js

theorem point_augment (U : Grid.Table P) (e : U [] = Taylor.mu₀ P) :
    augment (pointed U) = U := by
  funext js
  by_cases h : js = []
  · subst js; simp [augment,e]
  simp [augment,pointed,h]

variable [LinearOrder K]
variable (C : Charts K P)

/-- Restriction to polynomial coordinates without a dependency on either
excluded Laurent inputs or negative intermediate outputs. -/
theorem charts_iff :
    Equation C.labels (augment (Ordinary.cut C.map)) ↔ C.PolynomialIdentity := by
  have z : Ordinary.cut C.map [] = 0 := by
    funext w
    simp [Ordinary.cut,(C.certified 0).nil]
    intros
    ext z
    simp [Finsupp.filter_apply]
  rw [equation_at _ _ z,← test_iff C]
  rfl

/-- For matching positive Taylor coefficients, the empty-list value
is supplied independently as the literal suspended product. -/
theorem transport (U : Grid.Table P) (unit : U [] = Taylor.mu₀ P)
    (pos : ∀ js,js ≠ [] → Keys js → Equal (C.map js) (U js)) :
    Equation C.labels U ↔ C.PolynomialIdentity := by
  have same : Same C.map (pointed U) := by
    intro js s
    by_cases e : js = []
    · subst js
      rw [(C.certified 0).nil,pointed,if_pos rfl]
      exact fun _ _ => rfl
    rw [pointed,if_neg e]
    exact pos js e s
  have z : pointed U [] = 0 := if_pos rfl
  have eq := equation_at C.labels (pointed U) z
  rw [point_augment U unit] at eq
  rw [eq]
  constructor
  · intro e n j s w hw
    rw [same.target (closed C) j s w hw,same.source C.labels j s w hw]
    exact e j s w hw
  intro e n j s w hw
  rw [← same.target (closed C) j s w hw,← same.source C.labels j s w hw]
  exact e j s w hw

#print axioms equation_iff
#print axioms augment_source
#print axioms equation_at
#print axioms point_augment
#print axioms charts_iff
#print axioms transport
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
