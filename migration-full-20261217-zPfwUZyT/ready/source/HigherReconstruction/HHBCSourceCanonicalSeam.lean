import HigherReconstruction.HHBCSourceCanonicalPreCut
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
open DiscChart SourcePair
open scoped TensorProduct Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {W : ℕ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
local notation "J" => SourceFixed k I W

omit [CharZero k] [Fintype I] in
theorem castJ_head {a b : ℕ} (e : a=b) (x : J b) :
    castJ e.symm x = TaylorFixedSplit.castFixed e x := by
  subst b
  rfl

omit [CharZero k] [Fintype I] in
theorem source_cast_trans {a b c : ℕ} (e : a=b) (f : b=c) (z : J a) :
    castJ f (castJ e z) = castJ (e.trans f) z := by
  subst b
  subst c
  rfl

omit [CharZero k] [Fintype I] in
theorem source_flexible_cut (n l r : ℕ) (u : Fin (n+1)) (hl : l=u.val) (hr : r=n-u.val)
    (e : l+r=n) (z : J n) :
    TaylorCanonicalCut.cut (k:=k) (I:=I) (W:=W) n u z =
      TensorProduct.map (castJ (k:=k) (I:=I) (W:=W) hl).toLinearMap
        (castJ (k:=k) (I:=I) (W:=W) hr).toLinearMap
        (SourcePair.fixedCut (castJ e.symm z)) := by
  subst l
  subst r
  rw [TaylorCanonicalCut.cut_read,castJ_head]
  change _ = TensorProduct.map LinearMap.id LinearMap.id _
  rw [TensorProduct.map_id,LinearMap.id_apply]

#print axioms source_flexible_cut
#print axioms source_cast_trans
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
end
