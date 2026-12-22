import HigherReconstruction.DiagonalBRTVLiteralFinPermutation31
import HigherReconstruction.DiagonalBRTVLiteralFiniteIndexSkeleton31

/-! The actual original finite-index permutations are even in both
directions, with the original integer weights retained, not only
their parity classes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u
variable {A : Type u} [CommRing A] {f : A}

theorem literalFinPermutation_even31 {s t : Z2.Shape} [DecidableEq t.idx]
    (e : s.idx ≃ t.idx) (hw : ∀ j, t.w (e j) = s.w j) :
    (literalFinPermutation31 (A:=A) e) ∈ s.entries t A 0 := by
  intro i j hbad
  by_cases h : e j=i
  · exfalso
    apply hbad
    have hwt : t.w i = s.w j := (congrArg t.w h).symm.trans (hw j)
    rw [hwt]
    omega
  · change (if e j=i then (1:A) else 0) = 0
    exact if_neg h

private abbrev normalizedFinFactor31 (Q : Z2.Factor A f) :=
  literalFiniteIndexNormalizedOriginal31 Q

def literalFinPermutation_forward31 (Q : Z2.Factor A f) :
    Matrix (normalizedFinFactor31 Q).size.idx Q.size.idx A :=
  literalFinPermutation31 (A:=A) (J:=Q.size.idx) (L:=Fin (Fintype.card Q.size.idx))
    (Fintype.equivFin Q.size.idx)

def literalFinPermutation_backward31 (Q : Z2.Factor A f) :
    Matrix Q.size.idx (normalizedFinFactor31 Q).size.idx A := by
  classical
  exact literalFinPermutation31 (Fintype.equivFin Q.size.idx).symm

theorem literalFinPermutation_forwardEven31 (Q : Z2.Factor A f) :
    literalFinPermutation_forward31 Q ∈ Q.size.entries (normalizedFinFactor31 Q).size A 0 := by
  letI : DecidableEq (normalizedFinFactor31 Q).size.idx :=
    inferInstanceAs (DecidableEq (Fin (Fintype.card Q.size.idx)))
  refine literalFinPermutation_even31 (A:=A) (s:=Q.size) (t:=(normalizedFinFactor31 Q).size)
    (Fintype.equivFin Q.size.idx) ?_
  intro j
  change Q.size.w ((Fintype.equivFin Q.size.idx).symm ((Fintype.equivFin Q.size.idx) j)) = Q.size.w j
  rw [Equiv.symm_apply_apply]

theorem literalFinPermutation_backwardEven31 (Q : Z2.Factor A f) :
    literalFinPermutation_backward31 Q ∈ (normalizedFinFactor31 Q).size.entries Q.size A 0 := by
  classical
  apply literalFinPermutation_even31
  intro j
  rfl

#print axioms literalFinPermutation_forwardEven31
#print axioms literalFinPermutation_backwardEven31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
