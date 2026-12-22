import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutUpperD31
import HigherReconstruction.DiagonalBRTVNativeCochainUpperCutExtend31

/-! An upper comparison between two caps of the same literal rows.
It is explicitly the original-row cast followed by its inverse on the
other copy, in every degree from -n through and beyond zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ)
variable (C₁ C₂ : ActualNativeNegativeNatCap31 T n)

def actualNativeNegativeNatCutUpperCompare31 :
    ActualNativeCochainUpperCutCompare31 (actualNativeNegativeNatCutBounded31 T n C₁).cochain
      (actualNativeNegativeNatCutBounded31 T n C₂).cochain (-(n : ℤ)) where
  move i h :=
    (actualNativeNegativeCohCast31 (actualNativeNegativeNatCutUpperTerm31 T n C₂ i h).symm).comp
      (actualNativeNegativeCohCast31 (actualNativeNegativeNatCutUpperTerm31 T n C₁ i h))
  comm i h x := by
    let e₁ := actualNativeNegativeNatCutUpperTerm31 T n C₁ i h
    let e₂ := actualNativeNegativeNatCutUpperTerm31 T n C₂ i h
    let e₁' := actualNativeNegativeNatCutUpperTerm31 T n C₁ (i+1) (by omega)
    let e₂' := actualNativeNegativeNatCutUpperTerm31 T n C₂ (i+1) (by omega)
    let V := actualNativeNegativeNatCutRows31 T n C₁
    let W := actualNativeNegativeNatCutRows31 T n C₂
    let y := actualNativeNegativeCohCast31 e₁ x
    let d := actualNativeNegativeNatD31 V i x
    apply actualNativeNegativeCohCast_injective31 e₂'
    change actualNativeNegativeCohCast31 e₂' (actualNativeNegativeNatD31 W i
      (actualNativeNegativeCohCast31 e₂.symm y)) =
        actualNativeNegativeCohCast31 e₂' (actualNativeNegativeCohCast31 e₂'.symm
          (actualNativeNegativeCohCast31 e₁' d))
    calc
      _ = actualNativeNegativeNatD31 T i
          (actualNativeNegativeCohCast31 e₂ (actualNativeNegativeCohCast31 e₂.symm y)) :=
        actualNativeNegativeNatCutUpperD31 T n C₂ i h _
      _ = actualNativeNegativeNatD31 T i y :=
        congrArg (actualNativeNegativeNatD31 T i) (actualNativeNegativeCohCast_loop31 e₂.symm y)
      _ = actualNativeNegativeCohCast31 e₁' d := (actualNativeNegativeNatCutUpperD31 T n C₁ i h x).symm
      _ = _ := (actualNativeNegativeCohCast_loop31 e₂'.symm _).symm

#print axioms actualNativeNegativeNatCutUpperCompare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
