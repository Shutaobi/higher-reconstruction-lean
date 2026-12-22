import HigherReconstruction.DiagonalBRTVLiteralMatrixSlot31
import HigherReconstruction.DiagonalSelectedTwExtraction

/-! Assemble just the actual signed Fold.flat field for a supplied array
of literal degree-one slots on one roster. No Fold, new table, or
comparison is chosen in the hypothesis. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights Table.Suffix Table.Suffix.Line
universe u v
variable {k : Type u} {A : Type v} [Field k] [CommRing A]
  (φ : k →+* A) {f : A} {G : ℤ → Label f}
private abbrev literalFoldFlatTagTable21 (g : k →+* A) (s : A) := (literal g s).dg
local notation "Λ" => literalFoldFlatTagTable21 φ f

theorem literalFoldFlatTag_of_raw21 (R : Roster)
    (q : ∀ i j : R.I, ((Λ).hom (G (R.level j)) (G (R.level i))).X 1)
    (i j : R.I)
    (hRow : (G (R.level i)).down.D * raw φ (q i j) -
      twist 1 (raw φ (q i j) * (G (R.level j)).down.D) =
        -(∑ t : R.I, raw φ (q i t) * raw φ (q t j))) :
    tag (L:=Λ) (((Λ).hom (G (R.level j)) (G (R.level i))).d 1 (q i j)) =
      -(∑ t : R.I, Table.Suffix.Line.mul (tag (q i t)) (tag (q t j))) := by
  let P : R.I → ((Λ).hom (G (R.level j)) (G (R.level i))).X ((1 : ℤ)+1) :=
    fun t => (Λ).m rfl (q i t) (q t j)
  have hs : raw φ (-(∑ t : R.I, P t)) = -(∑ t : R.I, raw φ (P t)) := by
    let r : ((Λ).hom (G (R.level j)) (G (R.level i))).X ((1 : ℤ)+1) →+
        Matrix (G (R.level i)).down.size.idx (G (R.level j)).down.size.idx A :=
      { toFun := raw φ, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change r (-(∑ t : R.I, P t)) = -(∑ t : R.I, r (P t))
    rw [map_neg,map_sum]
  have hd : ((Λ).hom (G (R.level j)) (G (R.level i))).d 1 (q i j) =
      -(∑ t : R.I, P t) := by
    apply literalMatrixRaw_injective31 φ (G (R.level j)) (G (R.level i)) ((1 : ℤ)+1)
    rw [entry_d,hs]
    simpa only [P,entry_mul] using hRow
  calc
    _ = tag (L:=Λ) (-(∑ t : R.I, P t)) := congrArg (tag (L:=Λ)) hd
    _ = _ := by simp only [tag_neg,tag_sum,P,tag_mul]

#print axioms literalFoldFlatTag_of_raw21
end HigherReconstruction.PointRecovery.Morita.Z2
end
