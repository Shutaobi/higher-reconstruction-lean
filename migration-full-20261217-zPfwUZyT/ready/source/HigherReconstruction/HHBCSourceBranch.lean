import HigherReconstruction.HHBCSourceCanonicalSeam
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
open DiscChart SourcePair
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W) (o : Weight.Labels I)
local notation "J" => SourceFixed k I W
local notation "F" => TaylorCanonicalCut.F T
local notation "C" => TaylorCanonicalCut.cut (k:=k) (I:=I) (W:=W)
local notation "π" => TargetInvariant.parityFixed (Mixed.Grade k I W 1)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

def sourceRight (n m : ℕ) : J n →ₗ[k] InvariantCut.fixed (k:=k) (TargetAction.Degree P W) m :=
  match n with
  | 0 => 0
  | j+1 => (F j m).comp (asFixed o j)
local notation "R" => sourceRight T o

theorem source_branch_left (n l r a b : ℕ) (v : Fin (n+1)) (hl:l+1=v.val)
    (hr:r=n-v.val) (e:(l+r)+1=n) (z:J n) :
    TensorProduct.map (R v.val a) (F (n-v.val) b) (C n v z) =
    TensorProduct.map (R (l+1) a) (F r b) (inputLeftFixed l r (castJ e.symm z)) := by
  rw [source_flexible_cut n (l+1) r v hl hr (by omega) z]
  rw [TensorProduct.map_map]
  have e₁ : (R v.val a).comp (castJ hl).toLinearMap = R (l+1) a := by
    generalize v.val = q at hl ⊢
    subst q
    rfl
  have e₂ : (F (n-v.val) b).comp (castJ hr).toLinearMap = F r b := by
    generalize n-v.val = q at hr ⊢
    subst q
    rfl
  rw [e₁,e₂]
  unfold inputLeftFixed
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,source_cast_trans]

theorem source_branch_right (n l r a b : ℕ) (v : Fin (n+1)) (hl:l=v.val)
    (hr:r+1=n-v.val) (e:(l+r)+1=n) (z:J n) :
    TensorProduct.map ((F v.val a).comp (π v.val)) (R (n-v.val) b) (C n v z) =
    TensorProduct.map ((F l a).comp (π l)) (R (r+1) b) (inputRightFixed l r (castJ e.symm z)) := by
  rw [source_flexible_cut n l (r+1) v hl hr (by omega) z]
  rw [TensorProduct.map_map]
  have e₁ : ((F v.val a).comp (π v.val)).comp (castJ hl).toLinearMap = (F l a).comp (π l) := by
    generalize v.val = q at hl ⊢
    subst q
    rfl
  have e₂ : (R (n-v.val) b).comp (castJ hr).toLinearMap = R (r+1) b := by
    generalize n-v.val = q at hr ⊢
    subst q
    rfl
  rw [e₁,e₂]
  unfold inputRightFixed
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,source_cast_trans]

#print axioms source_branch_left
#print axioms source_branch_right

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
end
