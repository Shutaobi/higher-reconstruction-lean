import HigherReconstruction.DiagonalMoritaTransport

/-! A single actual forward dg leg carries the given closed and signed
rows, the given boundary witness, and every crossed product. This makes
no choice of a reverse raw map or of a new marked object. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (onCycles)
open scoped BigOperators
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {L M : Table.{u,v,w} k S}

theorem Arrow.mapClosedSignedRows21 (F : L.Arrow M) {X Y : S}
    {D : Type t} [Fintype D] (n : D → ℤ)
    (a : ∀ i, L.ZMap X Y (n i)) (b : ∀ i, L.ZMap Y X (-(n i)))
    (H : (L.hom X X).X (-1))
    (h : (∑ i, L.m (neg_add_cancel (n i)) (b i).val (a i).val) - L.id X =
      (L.hom X X).d (-1) H) :
    let a' : ∀ i, M.ZMap X Y (n i) := fun i => onCycles (F.f X Y) (n i) (a i)
    let b' : ∀ i, M.ZMap Y X (-(n i)) := fun i => onCycles (F.f Y X) (-(n i)) (b i)
    ((∑ i, M.m (neg_add_cancel (n i)) (b' i).val (a' i).val) - M.id X =
      (M.hom X X).d (-1) ((F.f X X).app (-1) H)) ∧
    (∀ i j : D,
      onCycles (F.f Y Y) (n i + -(n j)) (L.zcomp rfl (a i) (b j)) =
        M.zcomp rfl (a' i) (b' j)) := by
  intro a' b'
  have hsum :
      (F.f X X).app 0 (∑ i, L.m (neg_add_cancel (n i)) (b i).val (a i).val) =
        ∑ i, M.m (neg_add_cancel (n i)) (b' i).val (a' i).val := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact F.mul (neg_add_cancel (n i)) (b i).val (a i).val
  constructor
  · have hn := congrArg ((F.f X X).app 0) h
    rw [map_sub,hsum,F.one X] at hn
    exact hn.trans ((F.f X X).comm (-1) H).symm
  · intro i j
    exact Subtype.ext (F.mul rfl (a i).val (b j).val)

#print axioms Arrow.mapClosedSignedRows21
end HigherReconstruction.PointRecovery.Morita.Table
end
