import HigherReconstruction.DiagonalBRTVLiteralFoldHomotopySlot21
import HigherReconstruction.DiagonalBRTVLiteralFoldHomotopyDifferential21
import HigherReconstruction.DiagonalBRTVLiteralFoldHomotopyBoundaryRaw21
import HigherReconstruction.DiagonalBRTVLiteralFoldReturnDefect21

/-! Join the reads of the actual chosen Fold homotopy and its return
defect at the one fixed coefficient field. No small Fold, new homotopy
or coefficient field is chosen. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Table.Suffix
universe u v
variable {k : Type u} {I : Type v} [Field k] {L : Subfield k}
  {F : MvPowerSeries I k} {f : LiteralTreeLiftedPotential21 F L}
  {Q : Label F} {G : ℤ → Label F} {n : ℤ}
local notation "ψ" => algebraMap k (MvPowerSeries I k)
local notation "φ" => algebraMap L (MvPowerSeries I L)
local notation "g" => MvPowerSeries.map (σ:=I) L.subtype

open scoped Classical in
theorem literalFoldHomotopyBoundary_of_coefficientReads21
    (C : Fold (literal ψ F).dg G Q n) (dQ : LiteralTreeCoefficientFactor21 Q.down L f)
    (h : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L))
    (x : ∀ i : C.R.I, Matrix (G (C.R.level i)).down.size.idx Q.down.size.idx (MvPowerSeries I L))
    (p : ∀ i : C.R.I, Matrix Q.down.size.idx (G (C.R.level i)).down.size.idx (MvPowerSeries I L))
    (hh : h.map g = raw (k:=k) (f:=F) ψ C.h)
    (hx : ∀ i, (x i).map g = raw ψ (C.ex i))
    (hp : ∀ i, (p i).map g = raw ψ (C.ep i)) :
    let Q₀ := literalTreeChosenFactorLabel21 dQ
    let z := literalFoldHomotopySlot21 C dQ h hh
    let d : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L) :=
      raw (k:=L) (f:=f.val) φ (((literal φ f.val).dg.hom Q₀ Q₀).d (-1) z)
    d = (∑ i : C.R.I, p i * x i) -
      (1 : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L)) := by
  let Q₀ := literalTreeChosenFactorLabel21 dQ
  let z := literalFoldHomotopySlot21 C dQ h hh
  let d : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L) :=
    raw (k:=L) (f:=f.val) φ (((literal φ f.val).dg.hom Q₀ Q₀).d (-1) z)
  let r : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L) :=
    (∑ i : C.R.I, p i * x i) - 1
  change d = r
  have hz : (raw (k:=L) (f:=f.val) φ z).map g = raw (k:=k) (f:=F) ψ C.h :=
    (literalFoldHomotopySlot_read21 C dQ h hh).2
  have hDiff : d.map g = raw (k:=k) (f:=F) ψ (((literal ψ F).dg.hom Q Q).d (-1) C.h) :=
    literalFoldHomotopyDifferential_of_read21 C dQ z hz
  have hOld := literalFoldHomotopyBoundary_raw21 ψ C
  have hReturn := literalFoldReturnDefect_of_coefficientReads21 C x p hx hp
  exact LiteralTreeCoefficientFactor21.matrixCoefficient_injective21 (L:=L)
    (hDiff.trans (hOld.trans hReturn.symm))

#print axioms literalFoldHomotopyBoundary_of_coefficientReads21
end HigherReconstruction.PointRecovery.Morita.Z2
end
