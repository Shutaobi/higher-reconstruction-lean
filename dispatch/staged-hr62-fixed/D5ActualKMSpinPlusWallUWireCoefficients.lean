import D5ActualKMSpinPlusWallWireRawCuts

/-! The actual U principal leg gives the same constant values on
all original Wire generators. The reciprocal chart variable is intentionally not a Wire coordinate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusWallUConstantMap : ActualKMSpinPlusWallBase K →+* ActualKMSpinPlusWallUSixthOpen K :=
  (algebraMap (Polynomial (ActualKMSpinPlusWallBase K)) (ActualKMSpinPlusWallUSixthOpen K)).comp Polynomial.C

private theorem actualKMSpinPlusWallURawWireRead_coeff (a : OldUBase K) :
    actualKMSpinPlusWallURawWireRead K (MvPolynomial.C a) = actualKMSpinPlusWallUSixthBaseToOpen K a :=
  (congrArg (fun z : OldUChart K => actualKMSpinPlusWallOldURead K z) (firstURawToChart_C K a)).trans
    (actualKMSpinPlusWallOldURead_base K a)

theorem actualKMSpinPlusWallURawWireRead_K (a : K) :
    actualKMSpinPlusWallURawWireRead K (MvPolynomial.C (MvPolynomial.C a)) =
      actualKMSpinPlusWallUConstantMap K (actualKMSpinPlusWallRead K (MvPolynomial.C a)) :=
  (actualKMSpinPlusWallURawWireRead_coeff K (MvPolynomial.C a)).trans
    (congrArg (fun z : Polynomial (ActualKMSpinPlusWallBase K) =>
      algebraMap _ (ActualKMSpinPlusWallUSixthOpen K) z) (MvPolynomial.eval₂Hom_C _ _ _))

theorem actualKMSpinPlusWallURawWireRead_X :
    actualKMSpinPlusWallURawWireRead K (firstUProdX K) = actualKMSpinPlusWallUConstantMap K 0 :=
  (actualKMSpinPlusWallOldURead_WireX K).trans (map_zero (actualKMSpinPlusWallUConstantMap K)).symm

theorem actualKMSpinPlusWallURawWireRead_Y :
    actualKMSpinPlusWallURawWireRead K (firstUProdY K) =
      actualKMSpinPlusWallUConstantMap K (-(actualKMSpinPlusB K 0 * actualKMSpinPlusB K 1 * actualKMSpinPlusB K 2)) :=
  (actualKMSpinPlusWallOldURead_WireY K).trans
    (congrArg (fun z : Polynomial (ActualKMSpinPlusWallBase K) =>
      algebraMap _ (ActualKMSpinPlusWallUSixthOpen K) z) (map_neg Polynomial.C _).symm)

theorem actualKMSpinPlusWallURawWireRead_Z :
    actualKMSpinPlusWallURawWireRead K (MvPolynomial.C (oldUZ K)) =
      actualKMSpinPlusWallUConstantMap K (-((actualKMSpinPlusB K 3)^2)) :=
  (actualKMSpinPlusWallOldURead_WireZ K).trans
    (congrArg (fun z : Polynomial (ActualKMSpinPlusWallBase K) =>
      algebraMap _ (ActualKMSpinPlusWallUSixthOpen K) z) (map_neg Polynomial.C _).symm)

theorem actualKMSpinPlusWallURawWireRead_root (j : Fin 5) :
    actualKMSpinPlusWallURawWireRead K (MvPolynomial.C (oldURoot K j)) =
      actualKMSpinPlusWallUConstantMap K (actualKMSpinPlusB K j) :=
  (actualKMSpinPlusWallURawWireRead_coeff K (oldURoot K j)).trans
    (congrArg (fun z : Polynomial (ActualKMSpinPlusWallBase K) =>
      algebraMap _ (ActualKMSpinPlusWallUSixthOpen K) z) (actualKMSpinPlusWallUSixthBaseRead_root K j))

#print axioms actualKMSpinPlusWallURawWireRead_K
#print axioms actualKMSpinPlusWallURawWireRead_X
#print axioms actualKMSpinPlusWallURawWireRead_Y
#print axioms actualKMSpinPlusWallURawWireRead_Z
#print axioms actualKMSpinPlusWallURawWireRead_root
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
