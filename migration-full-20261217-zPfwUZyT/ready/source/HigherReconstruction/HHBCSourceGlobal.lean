import HigherReconstruction.HHBCSourceBranch
import HigherReconstruction.HHBCSourceInterior
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
open DiscChart SourcePair
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W) (o : Weight.Labels I)
local notation "J" => SourceFixed k I W
local notation "D" => TargetAction.Degree P W
local notation "F" => TaylorCanonicalCut.F T
local notation "R" => sourceRight T o
local notation "C" => TaylorCanonicalCut.cut (k:=k) (I:=I) (W:=W)
local notation "π" => TargetInvariant.parityFixed (Mixed.Grade k I W 1)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

private theorem right_endpoint (p q a b : ℕ) (h : q = 0) (x : J p ⊗[k] J q) :
    TensorProduct.map ((F p a).comp (π p)) (R q b) x = 0 := by
  subst q
  simp [sourceRight]

theorem cut_source (n a b : ℕ) (z : J n) :
    InvariantCut.fixedCut D (R n (a+b) z) =
      ∑ v : Fin (n+1),
        (TensorProduct.map (R v.val a) (F (n-v.val) b) (C n v z) +
         TensorProduct.map ((F v.val a).comp (π v.val)) (R (n-v.val) b) (C n v z)) := by
  cases n with
  | zero =>
      rw [Fin.sum_univ_one]
      simp [sourceRight]
  | succ m =>
      change InvariantCut.fixedCut D (F m (a+b) (asFixed o m z)) = _
      rw [TaylorCanonicalCut.deconcat]
      let left := fun v : Fin (m+2) =>
        TensorProduct.map (R v.val a) (F (m+1-v.val) b) (C (m+1) v z)
      let right := fun v : Fin (m+2) =>
        TensorProduct.map ((F v.val a).comp (π v.val)) (R (m+1-v.val) b) (C (m+1) v z)
      change _ = ∑ v, (left v + right v)
      rw [interior_seam_sum left right (by simp [left,sourceRight])
        (by
          exact right_endpoint T o _ _ a b (Nat.sub_self (m+1)) _)]
      apply Finset.sum_congr rfl
      intro u _
      let l := u.val
      let r := m-u.val
      have em : l+r=m := Nat.add_sub_of_le (Nat.le_of_lt_succ u.isLt)
      have e : (l+r)+1=m+1 := congrArg (·+1) em
      have hz : asFixed o (l+r) (castJ e.symm z) = castJ em.symm (asFixed o m z) := by
        generalize l+r = q at em e ⊢
        subst q
        rfl
      rw [TaylorCanonicalCut.cut_read, ← castJ_head, ← hz, canonical_source_pre_cut T o l r a b]
      have hl := left_seam_width u
      have hr := right_seam_width u
      have eL := source_branch_left T o (m+1) l r a b u.succ hl.1.symm hl.2.symm e z
      have eR := source_branch_right T o (m+1) l r a b u.castSucc hr.1.symm hr.2.symm e z
      exact (congrArg₂ (·+·) eL eR).symm

#print axioms cut_source
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
end
