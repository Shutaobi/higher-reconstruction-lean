import HigherReconstruction.OddRoofAdjusted
/-! The strict associated-graded isomorphism on the Clifford presentation
necessarily commutes with σ, hence restricts to an actual strict isomorphism
of the exterior Laurent presentations. Its GL and period are not fresh choices. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LinearRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (oddWeights k I) (oddWeights k J))

theorem sigma_comm (x : Clifford k I) : sigma (L.e x) = L.e (sigma x) := by
  let D := oddWeights k I
  have h : x ∈ ⨆ i, D.w i := by rw [D.direct.submodule_iSup_eq_top];trivial
  let A (y : Clifford k I) := sigma (L.e y) = L.e (sigma y)
  have z : A 0 := by simp [A]
  have add : ∀ y t, A y → A t → A (y+t) := by
    intro y t hy ht
    unfold A at *
    rw [map_add,map_add,hy,ht,map_add,map_add]
  refine Submodule.iSup_induction D.w (motive:=A) h ?_ z add
  intro n y hy
  refine D.reduce A hy ?_ z add
  intro a t ht gt
  change sigma (L.e t) = L.e (sigma t)
  rw [sigma_bigrade (L.grade.mp gt) (L.order.mp ht),sigma_bigrade gt ht,map_smul]

def projected (x : Exterior k I) : Exterior k J := (L.e (base x)).fst

theorem projected_base (x : Exterior k I) : base (projected L x) = L.e (base x) :=
  ((sigma_fixed _).mp (by rw [sigma_comm,sigma_base])).symm

theorem projected_back (x : Exterior k I) : projected L.symm (projected L x) = x := by
  apply base_inj
  rw [projected_base,projected_base]
  exact L.e.symm_apply_apply _

theorem projected_fwd (y : Exterior k J) : projected L (projected L.symm y) = y := by
  apply base_inj
  rw [projected_base,projected_base]
  exact L.e.apply_symm_apply _

theorem projected_order {a : ℕ} {x : Exterior k I} (h : x ∈ exactX k I a) :
    projected L x ∈ exactX k J a :=
  (L.order.mp (show base x ∈ exactC k I a from ⟨h,Submodule.zero_mem _⟩)).1

theorem projected_grade {n : ℤ} {x : Exterior k I} (h : x ∈ piece k I n) :
    projected L x ∈ piece k J n :=
  (L.grade.mp (show base x ∈ grade k I n from ⟨h,Submodule.zero_mem _⟩)).1

def downstairs : Unary.Strict (evenWeights k I) (evenWeights k J) where
  e := {
    toFun := projected L
    invFun := projected L.symm
    left_inv := projected_back L
    right_inv := projected_fwd L
    map_add' := by intro x y; simp [projected]
    map_smul' := by
      intro r x
      change (L.e (liftL (r • x))).fst = r • (L.e (liftL x)).fst
      rw [map_smul,map_smul,fst_smul] }
  mul x y := by
    apply base_inj
    change base (projected L (x*y)) = base (projected L x * projected L y)
    rw [projected_base,map_mul,L.mul,map_mul,projected_base,projected_base]
  order := by
    intro a x
    change x ∈ exactX k I a ↔ projected L x ∈ exactX k J a
    refine ⟨projected_order L,fun h => ?_⟩
    simpa only [projected_back] using projected_order L.symm h
  grade := by
    intro n x
    change x ∈ piece k I n ↔ projected L x ∈ piece k J n
    refine ⟨projected_grade L,fun h => ?_⟩
    simpa only [projected_back] using projected_grade L.symm h

theorem same_GL : evenGL (downstairs L) = oddGL L := by
  apply LinearEquiv.ext
  intro v
  have e : (downstairs L).e (sectionOne v) = sectionOne (oddGL L v) := by
    apply base_inj
    exact (projected_base L _).trans ((odd_formula L).1 v)
  rw [(even_formula (downstairs L)).1] at e
  simpa only [section_value] using congrArg (Characteristic.K.HExt.first k J) e

theorem squared_period : evenScalar (downstairs L) = (lambda L)^2 := by
  have e : (downstairs L).e (Unary.U k I) = (lambda L).val^2 • Unary.U k J := by
    change (L.e (base (Unary.U k I))).fst = _
    rw [(odd_formula L).2.2.2.2.1,fst_smul,fst_base]
  rw [(even_formula (downstairs L)).2.2.1] at e
  apply Units.ext
  have h : ((evenScalar (downstairs L)).val - (lambda L).val^2) • Unary.U k J = 0 := by
    rw [sub_smul,e,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right u_nonzero)

#print axioms sigma_comm
#print axioms projected_base
#print axioms downstairs
#print axioms same_GL
#print axioms squared_period
end LinearRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
