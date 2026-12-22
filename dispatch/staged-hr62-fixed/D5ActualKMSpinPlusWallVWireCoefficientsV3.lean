import D5ActualKMSpinPlusWallWireRawEndpoints

/-! The exact V affine Wire reading is scalar on every original
Wire generator, though the old V ratio itself is a variable. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
theorem actualKMSpinPlusWallVRawWireRead_coeff (a : OldUBase K) :
    actualKMSpinPlusWallVRawWireRead K (MvPolynomial.C a) =
      actualKMSpinPlusWallVBaseRead K a :=
  (congrArg (fun z : OldVChart K => actualKMSpinPlusWallOldVRead K z) (firstVRawToOldV_C K a)).trans
    (actualKMSpinPlusWallOldVRead_base K a)

omit [CharZero K] in
theorem actualKMSpinPlusWallVRawWireRead_K (a : K) :
    actualKMSpinPlusWallVRawWireRead K (MvPolynomial.C (MvPolynomial.C a)) =
      Polynomial.C (actualKMSpinPlusWallRead K (MvPolynomial.C a)) := by
  let f := actualKMSpinPlusWallOldVRead K
  let r := actualKMSpinPlusWallPivotRead K
  have h0 : firstVBaseToOldV K (MvPolynomial.C a) = oldVCoeff K (MvPolynomial.C a) :=
    MvPolynomial.eval₂Hom_C _ _ _
  have h1 : f (oldVCoeff K (MvPolynomial.C a)) = actualKMSpinPlusWallCoeff K (MvPolynomial.C a) :=
    (congrArg (fun b : EAt K 2 => r b) (oldToResidual_C K 2 (MvPolynomial.C a))).trans
      (actualKMSpinPlusWallPivotRead_coeff K (MvPolynomial.C a))
  calc
    _ = f (firstVRawToOldV K (MvPolynomial.C (MvPolynomial.C a))) := rfl
    _ = f (firstVBaseToOldV K (MvPolynomial.C a)) :=
      congrArg (fun z : OldVChart K => f z) (firstVRawToOldV_C K (MvPolynomial.C a))
    _ = f (oldVCoeff K (MvPolynomial.C a)) := congrArg (fun z : OldVChart K => f z) h0
    _ = actualKMSpinPlusWallCoeff K (MvPolynomial.C a) := h1
    _ = _ := MvPolynomial.eval₂Hom_C _ _ _

omit [CharZero K] in
theorem actualKMSpinPlusWallVRawWireRead_X :
    actualKMSpinPlusWallVRawWireRead K (firstUProdX K) = Polynomial.C 0 :=
  (actualKMSpinPlusWallOldVRead_WireX K).trans (map_zero Polynomial.C).symm

omit [CharZero K] in
theorem actualKMSpinPlusWallVRawWireRead_Y :
    actualKMSpinPlusWallVRawWireRead K (firstUProdY K) =
      Polynomial.C (-(actualKMSpinPlusB K 0 * actualKMSpinPlusB K 1 * actualKMSpinPlusB K 2)) :=
  (actualKMSpinPlusWallOldVRead_WireY K).trans (map_neg Polynomial.C _).symm

omit [CharZero K] in
theorem actualKMSpinPlusWallVRawWireRead_Z :
    actualKMSpinPlusWallVRawWireRead K (MvPolynomial.C (oldUZ K)) =
      Polynomial.C (-((actualKMSpinPlusB K 3)^2)) :=
  (actualKMSpinPlusWallOldVRead_WireZ K).trans (map_neg Polynomial.C _).symm

omit [CharZero K] in
theorem actualKMSpinPlusWallVRawWireRead_root (j : Fin 5) :
    actualKMSpinPlusWallVRawWireRead K (MvPolynomial.C (oldURoot K j)) =
      Polynomial.C (actualKMSpinPlusB K j) :=
  (actualKMSpinPlusWallVRawWireRead_coeff K (oldURoot K j)).trans (actualKMSpinPlusWallVBaseRead_root K j)

#print axioms actualKMSpinPlusWallVRawWireRead_K
#print axioms actualKMSpinPlusWallVRawWireRead_X
#print axioms actualKMSpinPlusWallVRawWireRead_Y
#print axioms actualKMSpinPlusWallVRawWireRead_Z
#print axioms actualKMSpinPlusWallVRawWireRead_root
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
