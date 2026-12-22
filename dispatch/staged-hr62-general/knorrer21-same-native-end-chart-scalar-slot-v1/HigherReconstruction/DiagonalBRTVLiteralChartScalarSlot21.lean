import HigherReconstruction.DiagonalBRTVLiteralMatrixSlot31

/-! Multiplication by the original coefficient ring in one curved End
slot is read by the actual literal chart in the same matrix slot.
This identity concerns representatives, not their quotient classes. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {F : A}

theorem literalChartScalarSlot21 (Q : Label F) (n : ℤ) (a : A)
    (z : Ar (castProbe Q) (castProbe Q) n) :
    (chart φ F).e Q Q n (a • z) =
      literalMatrixFromSlot31 φ Q Q n
        (a • literalMatrixToSlot31 φ Q Q n ((chart φ F).e Q Q n z)) := by
  let y : ((literal φ F).dg.hom Q Q).X n := (chart φ F).e Q Q n z
  let ρ : ((literal φ F).dg.hom Q Q).X n →
      Matrix Q.down.size.idx Q.down.size.idx A := raw φ (q:=Q) (r:=Q) (n:=n)
  apply literalMatrixRaw_injective31 φ Q Q n
  change ρ ((chart φ F).e Q Q n (a • z)) =
    ρ (literalMatrixFromSlot31 φ Q Q n (a • literalMatrixToSlot31 φ Q Q n y))
  calc
    _ = matrix (a • z) := read_at φ (q:=Q) (r':=Q) (a • z)
    _ = a • matrix z :=
      congrArg (fun s : Q.down.size.entries Q.down.size A n => s.val)
        ((equiv (castProbe Q) (castProbe Q) n).map_smul a z)
    _ = a • ρ y :=
      congrArg (fun m : Matrix Q.down.size.idx Q.down.size.idx A => a • m)
        (read_at φ (q:=Q) (r':=Q) z).symm
    _ = (a • literalMatrixToSlot31 φ Q Q n y).val :=
      congrArg (fun m : Matrix Q.down.size.idx Q.down.size.idx A => a • m)
        (literalMatrixToSlot_val31 φ Q Q n y).symm
    _ = _ :=
      (literalMatrixFromSlot_raw31 φ Q Q n (a • literalMatrixToSlot31 φ Q Q n y)).symm

#print axioms literalChartScalarSlot21
end HigherReconstruction.PointRecovery.Morita.Z2
end
