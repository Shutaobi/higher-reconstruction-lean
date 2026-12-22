import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Endomorphism

/-! A split copy of the geometric unit. The only comparison in
degree zero is Γ(X,O_X)=R, not an identification of the whole
endomorphism algebra or of its supported quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.UnitLine
open CategoryTheory
universe u v
set_option maxHeartbeats 700000
variable {C : Type v} [Category.{u} C]
    {L X : C} (j : L ⟶ X) (p : X ⟶ L) (h : j ≫ p = 𝟙 L)
private def unitProj : End X := p ≫ j
local notation "e" => (unitProj j p)

include h in
theorem collapse_unit {Y : C} (z : L ⟶ Y) : j ≫ p ≫ z = z := by
  rw [← Category.assoc,h,Category.id_comp]

include h in
theorem projector : e * e = e := by
  rw [End.mul_def]
  change (p ≫ j) ≫ p ≫ j = p ≫ j
  rw [Category.assoc,collapse_unit j p h]

include h in
theorem compress_insert (y : L ⟶ L) :
    j ≫ (p ≫ y ≫ j) ≫ p = y := by
  rw [Category.assoc p (y ≫ j) p,Category.assoc y j p,h,Category.comp_id,collapse_unit j p h]

variable {R : Type u} [CommRing R] [Preadditive C] [Linear R C]

include h in
theorem sandwich_iff (x : End X) (r : R) :
    e*x*e = r • e ↔ j ≫ x ≫ p = r • 𝟙 L := by
  have m : e*x*e = p ≫ (j ≫ x ≫ p) ≫ j := by
    simp only [End.mul_def,unitProj,Category.assoc]
  have unit : p ≫ (r • 𝟙 L) ≫ j = r • e := by
    rw [unitProj,Linear.smul_comp,Category.id_comp,Linear.comp_smul]
  rw [m,←unit]
  constructor
  · intro w
    exact (compress_insert j p h _).symm.trans
      ((congrArg (fun y : X ⟶ X => j ≫ y ≫ p) w).trans (compress_insert j p h _))
  · exact fun w => congrArg (fun y : L ⟶ L => p ≫ y ≫ j) w

include h in
theorem unit_corner (glob : Function.Bijective (algebraMap R (End L))) (x : End X) :
    ∃! r : R, e*x*e = r • e := by
  obtain ⟨r,hr⟩ := glob.surjective (j ≫ x ≫ p)
  have read (s : R) : e*x*e = s • e ↔ algebraMap R (End L) s = j ≫ x ≫ p := by
    rw [sandwich_iff j p h,Algebra.algebraMap_eq_smul_one]
    exact eq_comm
  exact ⟨r,(read r).mpr hr,fun s hs => glob.injective (((read s).mp hs).trans hr.symm)⟩

#print axioms projector
#print axioms sandwich_iff
#print axioms unit_corner
end HigherReconstruction.D5Contact.Formal.Geometry.UnitLine
