import HigherReconstruction.D5GeoCompletedChartUnitBySplit
import HigherReconstruction.D5GeoCompletedChartTiltSquare
import Mathlib.Algebra.Module.Prod

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.UnitLine
open CategoryTheory
universe u v
set_option maxHeartbeats 1050000
set_option maxRecDepth 7500

variable (R : Type u) [CommRing R]
  {C : Type v} [Category.{u} C] [Preadditive C] [Linear R C]
  {L X : C}

def residualSections (p : X ⟶ L) : Submodule R (L ⟶ X) where
  carrier := {z | z ≫ p = 0}
  zero_mem' := by
    change (0 : L ⟶ X) ≫ p = 0
    simp
  add_mem' {a b} ha hb := by
    change a ≫ p = 0 at ha
    change b ≫ p = 0 at hb
    change (a+b) ≫ p = 0
    rw [Preadditive.add_comp,ha,hb,add_zero]
  smul_mem' c a ha := by
    change a ≫ p = 0 at ha
    change (c • a) ≫ p = 0
    rw [Linear.smul_comp,ha,smul_zero]

variable (j : L ⟶ X) (p : X ⟶ L)
local notation "M" => (residualSections R p : Type u)

def rejoin : (R × M) →ₗ[R] (L ⟶ X) where
  toFun z := z.1 • j + z.2.val
  map_add' x y := by
    change (x.1+y.1) • j + (x.2.val + y.2.val) =
      x.1 • j + x.2.val + (y.1 • j + y.2.val)
    rw [add_smul,add_add_add_comm]
  map_smul' a x := by
    change (a*x.1) • j + a • x.2.val = a • (x.1 • j + x.2.val)
    rw [mul_smul,smul_add]

variable (h : j ≫ p = 𝟙 L) (glob : Function.Bijective (algebraMap R (End L)))

include h in
theorem component (x : R × M) : rejoin R j p x ≫ p = algebraMap R (End L) x.1 := by
  change (x.1 • j + x.2.val) ≫ p = _
  have hz : x.2.val ≫ p = 0 := x.2.property
  rw [Preadditive.add_comp,Linear.smul_comp,h,hz,add_zero,
    Algebra.algebraMap_eq_smul_one,End.one_def]

include h glob in
theorem rejoin_bijective : Function.Bijective (rejoin R j p) := by
  constructor
  · intro x y e
    have c : rejoin R j p x ≫ p = rejoin R j p y ≫ p :=
      congrArg (fun z : L ⟶ X => z ≫ p) e
    rw [component R j p h x,component R j p h y] at c
    have ha : x.1 = y.1 := glob.injective c
    refine Prod.ext ha (Subtype.ext ?_)
    change x.1 • j + x.2.val = y.1 • j + y.2.val at e
    rw [ha] at e
    exact add_left_cancel e
  · intro z
    obtain ⟨a,ha⟩ := glob.surjective (z ≫ p)
    have hz : z - a • j ∈ residualSections R p := by
      change (z - a • j) ≫ p = 0
      rw [Preadditive.sub_comp,Linear.smul_comp,h,←ha,
        Algebra.algebraMap_eq_smul_one,End.one_def,sub_self]
    refine ⟨(a,⟨z-a • j,hz⟩),?_⟩
    change a • j + (z-a • j) = z
    rw [add_comm,sub_add_cancel]

def asSections : (R × M) ≃ₗ[R] (L ⟶ X) :=
  LinearEquiv.ofBijective _ (rejoin_bijective R j p h glob)

theorem structural_section : asSections R j p h glob (1,0) = j := by
  change (1:R) • j + (0 : L ⟶ X) = j
  rw [one_smul,add_zero]

#print axioms component
#print axioms rejoin_bijective
#print axioms structural_section
end HigherReconstruction.D5Contact.Formal.Geometry.UnitLine
