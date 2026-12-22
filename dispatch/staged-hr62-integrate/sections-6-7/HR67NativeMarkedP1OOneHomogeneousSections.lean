import HigherReconstruction.HR67NativeMarkedP1OOnePolynomialFrames
import HigherReconstruction.HR67NativeMarkedP1OOneGluedSections

/-! The two degree-one homogeneous sections of the actual positive
gluing. The original chart pairs are (1, X) and (X, 1); compatibility
uses the very same reciprocal overlap and its positive transition.
The sections are unique with these exact projections, before any
transport to the manuscript's independently chosen L₁. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (R : Type u) [CommRing R]

theorem nativeSameFMarkedP1OOneRightPolynomialTwistedRead (W : (markedP1 R).Opens)
    (y : LineAffineRing R) :
    (nativeSameFMarkedP1OOneRightOverlap R).val.app (op W)
      (nativeSameFSpecPushPolynomialSection (lineInclude R true) W y) =
      nativeSameFSpecPushPolynomialSection (nativeSameFMarkedP1OOneCommonIncl R)
        W (lineCommonRead R (lineX R) * lineOtherRead R y) := by
  let k := nativeSameFMarkedP1OOneCommonIncl R
  let V := k ⁻¹ᵁ W
  let C := CommRingCat.of (LineCommonRing R)
  let a := (StructureSheaf.toOpen C V).hom
  let m := (nativeSameFMarkedP1OOneOverlapModuleIso R).hom
  let s : chartRing V := (nativeSameFMarkedP1OOneRightOverlapUntwisted R).val.app (op W)
    (nativeSameFSpecPushPolynomialSection (lineInclude R true) W y)
  change m.val.app (op V) s = a (lineCommonRead R (lineX R) * lineOtherRead R y)
  have hs : s = a (lineOtherRead R y) := nativeSameFMarkedP1OOneRightPolynomialRead R W y
  calc
    _ = m.val.app (op V) (a (lineOtherRead R y)) :=
      congrArg (fun v : chartRing V => m.val.app (op V) v) hs
    _ = _ := (nativeSameFMarkedP1OOneOverlapModuleIso_hom_reads R V
      (a (lineOtherRead R y))).trans ((a.map_mul (lineCommonRead R (lineX R)) (lineOtherRead R y)).symm)

theorem nativeSameFMarkedP1OOnePolynomialPair_glues (W : (markedP1 R).Opens)
    (x y : LineAffineRing R)
    (h : lineCommonRead R x = lineCommonRead R (lineX R) * lineOtherRead R y) :
    ∃! z : chartSections W (nativeSameFMarkedP1OOneGlued R),
      (nativeSameFMarkedP1OOneLeftFrame R).val.app (op W) z =
        nativeSameFSpecPushPolynomialSection (lineInclude R false) W x ∧
      (nativeSameFMarkedP1OOneRightFrame R).val.app (op W) z =
        nativeSameFSpecPushPolynomialSection (lineInclude R true) W y := by
  apply nativeSameFMarkedP1OOneGlued_sections_existsUnique R W
  exact (nativeSameFMarkedP1OOneLeftPolynomialRead R W x).trans
    ((congrArg (nativeSameFSpecPushPolynomialSection
      (nativeSameFMarkedP1OOneCommonIncl R) W) h).trans
        (nativeSameFMarkedP1OOneRightPolynomialTwistedRead R W y).symm)

theorem nativeSameFMarkedP1OOneHomogeneousLeft :
    ∃! z : chartSections (⊤ : (markedP1 R).Opens) (nativeSameFMarkedP1OOneGlued R),
      (nativeSameFMarkedP1OOneLeftFrame R).val.app (op ⊤) z =
        nativeSameFSpecPushPolynomialSection (lineInclude R false) ⊤ 1 ∧
      (nativeSameFMarkedP1OOneRightFrame R).val.app (op ⊤) z =
        nativeSameFSpecPushPolynomialSection (lineInclude R true) ⊤ (lineX R) := by
  apply nativeSameFMarkedP1OOnePolynomialPair_glues
  rw [map_one, lineOtherRead_x, lineCommon_mul_inv]

theorem nativeSameFMarkedP1OOneHomogeneousRight :
    ∃! z : chartSections (⊤ : (markedP1 R).Opens) (nativeSameFMarkedP1OOneGlued R),
      (nativeSameFMarkedP1OOneLeftFrame R).val.app (op ⊤) z =
        nativeSameFSpecPushPolynomialSection (lineInclude R false) ⊤ (lineX R) ∧
      (nativeSameFMarkedP1OOneRightFrame R).val.app (op ⊤) z =
        nativeSameFSpecPushPolynomialSection (lineInclude R true) ⊤ 1 := by
  apply nativeSameFMarkedP1OOnePolynomialPair_glues
  rw [map_one, mul_one]

#print axioms nativeSameFMarkedP1OOneRightPolynomialTwistedRead
#print axioms nativeSameFMarkedP1OOnePolynomialPair_glues
#print axioms nativeSameFMarkedP1OOneHomogeneousLeft
#print axioms nativeSameFMarkedP1OOneHomogeneousRight
end HigherReconstruction.D5ActualAffine
end
