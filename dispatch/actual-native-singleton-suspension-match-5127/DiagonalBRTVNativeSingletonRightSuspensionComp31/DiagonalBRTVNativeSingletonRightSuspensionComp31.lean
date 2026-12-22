import HigherReconstruction.DiagonalBRTVNativeSingletonRightSuspendedPost31
import HigherReconstruction.DiagonalBRTVNativeSizedRightClosedPost31
import HigherReconstruction.DiagonalBRTVNativeSizedRightYonedaRow31

/-! The two actual composites of the signed singleton comparison
are the literal original homogeneous products, with and without
the suspension, respectively. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalNativeSizedRight31
universe u v
variable {k : Type u} [Field k] {S : Type v}
variable {L : Table.{u,v,v} k S} {X Y : S}
variable (f : L.ZMap X Y 1) (g : L.ZMap Y X (-1))

theorem singletonRightSuspendDownUp31 :
    times (zero_add (0:ℤ)) (closedMap (singletonRightSuspendDown31 g))
      (closedMap (singletonRightSuspendUp31 f)) =
      (sizedRightRow31 L X (singletonRightRep31 L X)).app 0 (L.m (neg_add_cancel (1:ℤ)) g.val f.val) := by
  apply graded_ext
  intro U q t e x
  obtain ⟨rfl⟩ : q=t := by omega
  rw [closedPost_at31 (singletonRightSuspendDown31 g) _ U (zero_add q) x]
  let a : (1:ℤ)+q=q+1 := by omega
  let b : (-1:ℤ)+(q+1)=q := by omega
  change L.m b g.val (L.m a f.val x) =
    L.m (zero_add q) (L.m (neg_add_cancel (1:ℤ)) g.val f.val) x
  exact (L.reassoc (neg_add_cancel (1:ℤ)) (zero_add q) a b g.val f.val x).symm

theorem singletonRightSuspendUpDown31 :
    times (zero_add (0:ℤ)) (closedMap (singletonRightSuspendUp31 f))
      (closedMap (singletonRightSuspendDown31 g)) =
      singletonRightSuspendedPost31 (L.m (add_neg_cancel (1:ℤ)) f.val g.val) := by
  apply graded_ext
  intro U q t e x
  obtain ⟨rfl⟩ : q=t := by omega
  rw [closedPost_at31 (singletonRightSuspendUp31 f) _ U (zero_add q) x]
  let a : (1:ℤ)+q=q+1 := by omega
  let b : (-1:ℤ)+(q+1)=q := by omega
  change L.m a f.val (L.m b g.val x) =
    L.m (zero_add (q+1)) (L.m (add_neg_cancel (1:ℤ)) f.val g.val) x
  exact (L.reassoc (add_neg_cancel (1:ℤ)) (zero_add (q+1)) b a f.val g.val x).symm

#print axioms singletonRightSuspendDownUp31
#print axioms singletonRightSuspendUpDown31
end HigherReconstruction.PointRecovery.Morita.Table
end
