import HigherReconstruction.DiagonalBRTVBoundedPerfPreimage
import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstLocalization

/-! The perfect inverse image under the actual first localization.
No second quotient or native Yoneda comparison is assumed here. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

/-- The object predicate for a one-step quotient modeling the successive
acyclic and perfect quotients, once the comparison has been established. -/
def actualK (R : Type u) [CommRing R] : BoundedCoh R → Prop :=
  perfPreimage (qAc R).obj

theorem acyclic_mem_actualK (A : BoundedCoh R) (hA : Acyclic A) : actualK R A := by
  refine acyclic_mem_perfPreimage (qAc R).obj
    (fun _ _ f => (qAc R).map f) ?_ A hA
  intro B hq
  exact qAc_inverts (R:=R) (show zeroComplex R ⟶ B from zeroTo B) hq

#print axioms acyclic_mem_actualK
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
