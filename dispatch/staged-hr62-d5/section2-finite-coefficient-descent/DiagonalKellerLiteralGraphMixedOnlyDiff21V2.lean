import HigherReconstruction.DiagonalKellerLiteralGraphMixedOnlyScan21
import HigherReconstruction.DiagonalWalkRawDiff31

/-! Actual raw graph differential preserves mixed-only support. Its
output derivative, the two outer faces, and the full original
recursive face sum are those of the same literal graph. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

theorem literalGraphMixedOnly_rawDiff21 {r : ℤ} (f : RawTerms31 (glue F) r)
    (hf : LiteralGraphMixedOnly21 F (rawCoeff31 f)) :
    LiteralGraphMixedOnly21 F (rawCoeff31 (rawDiff31 (glue F) r f)) := by
  intro x y n hxy w h
  have e : w.deg+r+1=n := by omega
  cases e
  have hCoeff : rawCoeff31 f w (rfl : w.deg+r=w.deg+r) = 0 :=
    hf hxy w rfl
  exact (rawDiff31_read w (rfl : w.deg+r=w.deg+r) f).trans (by
    rw [hCoeff,literalGraphMixedOnly_rhs_zero21 F (rawCoeff31 f) hf hxy,map_zero,sub_zero])

#print axioms literalGraphMixedOnly_rawDiff21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
