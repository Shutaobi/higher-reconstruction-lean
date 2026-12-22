import D5ActualMeetEndGenuineRestrictFace
import D5ActualMeetEndInsideSeparated
import D5ActualGlobalEndSheafScalar

/-! A structure section on W acts on the genuine meet coefficient
C_W(T) by its original restrictions, not by a choice of extension to X.
The genuine restriction carries this scalar to the original one on V. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

private theorem nativeActualMeetOpenScalar_mul_comm (R : CommRingCat.{u}) (a b : R) :
    a * b = b * a :=
  @mul_comm R (inferInstanceAs (CommMagma R)) a b

def nativeActualMeetEndOnOpenScalar (V : X.Opens) (T : X.Modules) (a : chartRing V) :
    Module.End (chartRing V) (chartSections V T) where
  toFun x := a • x
  map_add' x y := smul_add a x y
  map_smul' b x := by
    change a • (b • x) = b • (a • x)
    let R : CommRingCat.{u} := X.presheaf.obj (op V)
    have h : a * b = b * a := nativeActualMeetOpenScalar_mul_comm R a b
    calc
      a • (b • x) = (a * b) • x := (mul_smul a b x).symm
      _ = (b * a) • x := congrArg (fun c : chartRing V => c • x) h
      _ = b • (a • x) := mul_smul b a x

private def nativeActualMeetEndOpenScalarFamily (W : X.Opens) (T : X.Modules)
    (a : chartRing W) : AtlasLocalEnd T W where
  on V h := nativeActualMeetEndOnOpenScalar V T (nativeActualOpenRingRestriction W V h a)
  natural U V h hU x := by
    let y : chartSections V T := T.val.map (homOfLE h).op x
    let r : chartRing U := nativeActualOpenRingRestriction W U hU a
    change nativeActualOpenRingRestriction W V (h.trans hU) a • y =
      T.val.map (homOfLE h).op (r • x)
    have scalar := nativeActualOpenRingRestriction_comp_apply W U V hU h a
    change nativeActualOpenRingRestriction W V (h.trans hU) a =
      (X.ringCatSheaf.val.map (homOfLE h).op).hom r at scalar
    exact (congrArg (fun b : chartRing V => b • y) scalar).trans
      (T.val.map_smul (homOfLE h).op r x).symm

def nativeActualMeetEndOpenScalar (W : X.Opens) (T : X.Modules) (a : chartRing W) :
    End (nativeActualMeetCoefficientSheaf W T) :=
  (nativeActualMeetEndOpenScalarFamily W T a).meetEnd

theorem nativeActualMeetEndOpenScalar_eval (W Z : X.Opens) (T : X.Modules) (a : chartRing W)
    (x : chartSections Z (nativeActualMeetCoefficientSheaf W T)) :
    evalLinear Z (nativeActualMeetCoefficientSheaf W T) (nativeActualMeetEndOpenScalar W T a) x =
      (show chartSections Z (nativeActualMeetCoefficientSheaf W T) from
        (nativeActualOpenRingRestriction W (Z ⊓ W) inf_le_right a) •
          (show chartSections (Z ⊓ W) T from x)) :=
  (nativeActualMeetEndOpenScalarFamily W T a).meetEnd_eval Z x

theorem nativeActualMeetEndOpenScalar_insideRead (W V : X.Opens) (h : V ≤ W)
    (T : X.Modules) (a : chartRing W) :
    nativeActualMeetInsideEndRead W V h T (nativeActualMeetEndOpenScalar W T a) =
      nativeActualMeetEndOnOpenScalar V T (nativeActualOpenRingRestriction W V h a) :=
  (nativeActualMeetEndOpenScalarFamily W T a).meetEnd_inside_read V h

theorem nativeActualMeetEndOpenScalar_restrict (W V : X.Opens) (h : V ≤ W)
    (T : X.Modules) (a : chartRing W) :
    nativeActualMeetEndRestrict W V h T (nativeActualMeetEndOpenScalar W T a) =
      nativeActualMeetEndOpenScalar V T (nativeActualOpenRingRestriction W V h a) := by
  apply nativeActualMeetEnd_eq_of_insideReads V T
  intro Z hZ
  let scalar := nativeActualMeetEndOnOpenScalar Z T
  calc
    _ = nativeActualMeetInsideEndRead W Z (hZ.trans h) T (nativeActualMeetEndOpenScalar W T a) :=
      nativeActualMeetEndRestrict_insideRead W V Z h hZ T _
    _ = scalar (nativeActualOpenRingRestriction W Z (hZ.trans h) a) :=
      nativeActualMeetEndOpenScalar_insideRead W Z (hZ.trans h) T a
    _ = scalar (nativeActualOpenRingRestriction V Z hZ (nativeActualOpenRingRestriction W V h a)) :=
      congrArg scalar (nativeActualOpenRingRestriction_comp_apply W V Z h hZ a)
    _ = _ := (nativeActualMeetEndOpenScalar_insideRead V Z hZ T
      (nativeActualOpenRingRestriction W V h a)).symm

#print axioms nativeActualMeetEndOpenScalar_eval
#print axioms nativeActualMeetEndOpenScalar_insideRead
#print axioms nativeActualMeetEndOpenScalar_restrict
end HigherReconstruction.D5ActualAffine
end
