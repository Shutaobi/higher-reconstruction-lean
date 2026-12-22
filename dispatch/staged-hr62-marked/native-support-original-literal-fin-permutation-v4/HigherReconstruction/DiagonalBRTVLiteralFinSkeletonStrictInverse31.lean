import HigherReconstruction.DiagonalBRTVLiteralFinSkeletonClosed31

/-! The two actual closed permutations compose strictly to the
original identities, at the original label and the finite-index
one. This is a strict source-side skeleton witness, not a
smaller target comparison or a shrinking of a dg zigzag. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {f : A} (φ : k →+* A)
set_option maxRecDepth 5350
set_option synthInstance.maxHeartbeats 155000
private abbrev literalSkeletonLocalTable31 (φ : k →+* A) (f : A) := (Z2.literal φ f).dg
local notation "ℒ" => literalSkeletonLocalTable31 φ f

theorem literalFinSkeleton_leftInv31 (Q : Z2.Label f) :
    (ℒ).m (zero_add (0:ℤ)) (literalFinSkeletonBackwardZMap31 φ Q).val
      (literalFinSkeletonForwardZMap31 φ Q).val = (ℒ).id Q := by
  classical
  apply Subtype.ext
  change Z2.raw φ ((ℒ).m (zero_add (0:ℤ)) (literalFinSkeletonBackwardZMap31 φ Q).val
      (literalFinSkeletonForwardZMap31 φ Q).val) = Z2.raw φ ((ℒ).id Q)
  rw [Z2.entry_mul,Z2.entry_id]
  change literalFinPermutation31 (Fintype.equivFin Q.down.size.idx).symm *
    literalFinPermutation31 (Fintype.equivFin Q.down.size.idx) = (1 : Matrix Q.down.size.idx Q.down.size.idx A)
  exact literalFinPermutation_inverse_left31 (Fintype.equivFin Q.down.size.idx)

theorem literalFinSkeleton_rightInv31 (Q : Z2.Label f) :
    (ℒ).m (zero_add (0:ℤ)) (literalFinSkeletonForwardZMap31 φ Q).val
      (literalFinSkeletonBackwardZMap31 φ Q).val = (ℒ).id (literalFinSkeletonNormLabel31 Q) := by
  classical
  apply Subtype.ext
  change Z2.raw φ ((ℒ).m (zero_add (0:ℤ)) (literalFinSkeletonForwardZMap31 φ Q).val
      (literalFinSkeletonBackwardZMap31 φ Q).val) =
      Z2.raw φ ((ℒ).id (literalFinSkeletonNormLabel31 Q))
  rw [Z2.entry_mul,Z2.entry_id]
  let L := Fin (Fintype.card Q.down.size.idx)
  have hp : literalFinPermutation31 (Fintype.equivFin Q.down.size.idx) *
      literalFinPermutation31 (Fintype.equivFin Q.down.size.idx).symm =
        (1 : Matrix L L A) :=
    literalFinPermutation_inverse_right31 (Fintype.equivFin Q.down.size.idx)
  have hOne (d e : DecidableEq L) :
      (letI := d; (1 : Matrix L L A)) = (letI := e; (1 : Matrix L L A)) := by
    rw [Subsingleton.elim d e]
  exact hp.trans (hOne (inferInstanceAs (DecidableEq (Fin (Fintype.card Q.down.size.idx))))
    (Classical.decEq L))

theorem literalFinSkeleton_covers_strict31 (Q : Z2.Label f) :
    ∃ X : LiteralFiniteIndexFactor31 A f,
      ∃ p : (ℒ).ZMap Q (literalFiniteIndexSkeletonLabel31 X) 0,
      ∃ q : (ℒ).ZMap (literalFiniteIndexSkeletonLabel31 X) Q 0,
        (ℒ).m (zero_add (0:ℤ)) q.val p.val = (ℒ).id Q ∧
        (ℒ).m (zero_add (0:ℤ)) p.val q.val = (ℒ).id (literalFiniteIndexSkeletonLabel31 X) :=
  ⟨literalFiniteIndexNormalizeFactor31 Q.down,literalFinSkeletonForwardZMap31 φ Q,
    literalFinSkeletonBackwardZMap31 φ Q,literalFinSkeleton_leftInv31 φ Q,literalFinSkeleton_rightInv31 φ Q⟩

#print axioms literalFinSkeleton_leftInv31
#print axioms literalFinSkeleton_rightInv31
#print axioms literalFinSkeleton_covers_strict31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
