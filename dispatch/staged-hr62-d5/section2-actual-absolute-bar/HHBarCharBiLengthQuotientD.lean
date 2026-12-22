import HigherReconstruction.HHBarCharBiLengthQuotient
import HigherReconstruction.HHBarCharBiTopSliceDifferential

/-! Differential compatibility of the actual bar quotient, not merely
of the underlying vector-space quotient. Both maps are induced by the
same two-ended bar differential and the same fixed-length projection. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} (D : RawDG k g)

def actualBarStageD (n : ℕ) : Module.End k ↥(actualBarLengthStep k A n) :=
  LinearMap.codRestrict (actualBarLengthStep k A n)
    ((bd D).comp (actualBarLengthStep k A n).subtype)
    (fun z => ⟨bd_long D z.val,upperWords_bd D (Submodule.mem_inf.mp z.property).2⟩)

theorem actualBarStageD_preservesPrevious (n : ℕ) :
    actualBarPrevious k A n ≤ (actualBarPrevious k A n).comap (actualBarStageD D n) := by
  intro x hx
  exact upperWords_bd_previous D hx

def actualBarQuotientD (n : ℕ) :
    Module.End k (↥(actualBarLengthStep k A n) ⧸ actualBarPrevious k A n) :=
  (actualBarPrevious k A n).mapQ (actualBarPrevious k A n) (actualBarStageD D n)
    (actualBarStageD_preservesPrevious D n)

theorem actualBarQuotientD_mk (n : ℕ) (z : actualBarLengthStep k A n) :
    actualBarQuotientD D n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (actualBarStageD D n z) :=
  Submodule.mapQ_apply _ _ _ _

theorem actualBarLengthQuotient_mapD (n : ℕ)
    (z : ↥(actualBarLengthStep k A n) ⧸ actualBarPrevious k A n) :
    actualBarLengthQuotient n (actualBarQuotientD D n z) =
      actualTopLengthD D n (actualBarLengthQuotient n z) := by
  refine Submodule.Quotient.induction_on _ z (fun x => ?_)
  rw [actualBarQuotientD_mk]
  change actualTopFromQuotient n (Submodule.Quotient.mk (actualBarStageD D n x)) =
    actualTopLengthD D n (actualTopFromQuotient n (Submodule.Quotient.mk x))
  rw [actualTopFromQuotient_mk,actualTopFromQuotient_mk]
  apply Subtype.ext
  exact (actualTopLengthD_read D (Submodule.mem_inf.mp x.property).2).symm

theorem actualBarQuotientD_sq (n : ℕ)
    (z : ↥(actualBarLengthStep k A n) ⧸ actualBarPrevious k A n) :
    actualBarQuotientD D n (actualBarQuotientD D n z) = 0 := by
  apply (actualBarLengthQuotient n).injective
  rw [actualBarLengthQuotient_mapD,actualBarLengthQuotient_mapD,actualTopLengthD_sq,map_zero]

#print axioms actualBarQuotientD_mk
#print axioms actualBarLengthQuotient_mapD
#print axioms actualBarQuotientD_sq
end HigherReconstruction.Characteristic.DiagonalBar
