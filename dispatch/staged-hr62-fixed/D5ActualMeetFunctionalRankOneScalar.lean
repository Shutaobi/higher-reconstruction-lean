import D5ActualFunctionalRankOneOnOpen
import D5ActualMeetEndOpenScalar
import D5ActualMeetEndOpenModule

/-! Linearity in the vector of the rank-one operation for the genuine
O(W)-action on the same End. The scalar on every inner open is the
restriction of the very same a on W. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} {T : X.Modules}

theorem nativeActualMeetFunctionalRankOne_smul (W : X.Opens)
    (p : T ⟶ nativeStructureModule X) (a : chartRing W) (m : chartSections W T) :
    nativeActualMeetFunctionalRankOne W p (a • m) =
      @SMul.smul (X.presheaf.obj (op W)) (End (nativeActualMeetCoefficientSheaf W T))
        (nativeActualMeetEndOpenModule W T).toSMul a (nativeActualMeetFunctionalRankOne W p m) := by
  rw [nativeActualMeetEndOpenModule_smul]
  apply nativeActualMeetEnd_eq_of_insideReads W T
  intro V h
  let read := nativeActualMeetInsideEndReadRingHom W V h T
  let r := nativeActualSectionsRestriction W V h T
  let b : chartRing V := nativeActualOpenRingRestriction W V h a
  let S := nativeActualMeetEndOpenScalar W T a
  let f := nativeActualMeetFunctionalRankOne W p
  have hS : read S = nativeActualMeetEndOnOpenScalar V T b :=
    nativeActualMeetEndOpenScalar_insideRead W V h T a
  have hf (y : chartSections W T) : read (f y) = nativeActualFunctionalRankOneAt V p (r y) :=
    nativeActualMeetFunctionalRankOne_insideRead W V h p y
  have hr : (r (a • m) : chartSections V T) = b • (r m : chartSections V T) := by
    change T.val.map (homOfLE h).op (a • m) =
      (X.ringCatSheaf.val.map (homOfLE h).op).hom a • T.val.map (homOfLE h).op m
    exact T.val.map_smul (homOfLE h).op a m
  change read (f (a • m)) = read (S * f m)
  rw [read.map_mul, hS, hf (a • m), hf m]
  apply LinearMap.ext
  intro x
  let d := nativeActualFunctionalAt V p x
  let R : CommRingCat.{u} := X.presheaf.obj (op V)
  have hc : d * b = b * d := @mul_comm R (inferInstanceAs (CommMagma R)) d b
  change d • (r (a • m) : chartSections V T) = b • (d • (r m : chartSections V T))
  calc
    _ = d • (b • (r m : chartSections V T)) := congrArg (fun y : chartSections V T => d • y) hr
    _ = (d * b) • (r m : chartSections V T) := (mul_smul d b (r m)).symm
    _ = (b * d) • (r m : chartSections V T) := congrArg (fun t : chartRing V => t • r m) hc
    _ = _ := mul_smul b d (r m)

#print axioms nativeActualMeetFunctionalRankOne_smul
end HigherReconstruction.D5ActualAffine
end
