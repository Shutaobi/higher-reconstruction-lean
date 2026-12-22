import HigherReconstruction.DiagonalBRTVLiteralClosedTreeCoefficientCover21
import HigherReconstruction.DiagonalSelectedTwExtraction

/-! Coefficients of one already given original signed Fold. Use the exact
finite roster, without collecting the whole indexed G family or choosing
a field separately from the rest of the reconstruction data. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open ContactDescent.Small Table.Suffix
universe u v
variable {k : Type u} {I : Type v} [Field k] {F : MvPowerSeries I k}
  {Q : Label F} {G : ℤ → Label F} {n : ℤ}
local notation "ψ" => algebraMap k (MvPowerSeries I k)
local notation "Read" => LiteralTreeMatrixHasCoefficients21 (k:=k) (I:=I)
private abbrev foldCoverRoster21 (C : Fold (literal ψ F).dg G Q n) : Roster := C.R

private abbrev foldCoverLevelLabel21 (C : Fold (literal ψ F).dg G Q n)
    (i : Roster.I (foldCoverRoster21 C)) : Label F :=
  G (Roster.level (foldCoverRoster21 C) i)

structure LiteralFoldRawCoefficientSupport21
    (C : Fold (literal ψ F).dg G Q n) (L : Subfield k) : Prop where
  ownFactor : Read L Q.down.D
  levelFactors : ∀ i : Roster.I (foldCoverRoster21 C), Read L ((foldCoverLevelLabel21 C i).down.D)
  slots : ∀ i j : Roster.I (foldCoverRoster21 C), Read L (raw ψ (C.q i j))
  ex : ∀ i : Roster.I (foldCoverRoster21 C), Read L (raw ψ (C.ex i))
  ep : ∀ i : Roster.I (foldCoverRoster21 C), Read L (raw ψ (C.ep i))
  h : Read L (raw ψ C.h)

theorem literalFold_rawCoefficientCover21 [Finite I] (C : Fold (literal ψ F).dg G Q n) :
    Cover (fun L : Subfield k => LiteralFoldRawCoefficientSupport21 C L) := by
  have hd := Cover.rectangularMatrix21 Q.down.D
  have hG := Cover.all (P:=fun (i : Roster.I (foldCoverRoster21 C)) L => Read L ((foldCoverLevelLabel21 C i).down.D))
    (fun i => Cover.rectangularMatrix21 ((foldCoverLevelLabel21 C i).down.D))
  have hq := Cover.all (P:=fun (ij : Roster.I (foldCoverRoster21 C) × Roster.I (foldCoverRoster21 C)) L =>
    Read L (raw ψ (C.q ij.1 ij.2))) (fun ij => Cover.rectangularMatrix21 (raw ψ (C.q ij.1 ij.2)))
  have hx := Cover.all (P:=fun (i : Roster.I (foldCoverRoster21 C)) L => Read L (raw ψ (C.ex i)))
    (fun i => Cover.rectangularMatrix21 (raw ψ (C.ex i)))
  have hp := Cover.all (P:=fun (i : Roster.I (foldCoverRoster21 C)) L => Read L (raw ψ (C.ep i)))
    (fun i => Cover.rectangularMatrix21 (raw ψ (C.ep i)))
  have hh := Cover.rectangularMatrix21 (raw ψ C.h)
  exact (((((hd.both hG).both hq).both hx).both hp).both hh).imp
    (fun _ ⟨⟨⟨⟨⟨hd,hG⟩,hq⟩,hx⟩,hp⟩,hh⟩ => ⟨hd,hG,fun i j => hq (i,j),hx,hp,hh⟩)

#print axioms LiteralFoldRawCoefficientSupport21
#print axioms literalFold_rawCoefficientCover21
end HigherReconstruction.PointRecovery.Morita.Z2
end
