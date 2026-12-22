import HigherReconstruction.HHBCSourcePreCut
import HigherReconstruction.OddRoofDRTaylorCanonicalCut
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
open DiscChart TargetAction SourcePair TaylorCanonicalCut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W) (o : Weight.Labels I)
local notation "B" => Mixed.Grade k I W 1
local notation "J" => SourceFixed k I W
local notation "D" => TargetAction.Degree P W
local notation "K" => InvariantCut.fixed (k:=k) D

omit [CharZero k] [Fintype I] in
theorem source_parity_same (m : ℕ) :
    SourcePair.parityFixed (k:=k) (I:=I) (W:=W) m =
      TargetInvariant.parityFixed B m := by
  have e : parityOrdered (k:=k) (I:=I) (W:=W) m = TargetCoUnary.parity B m := by
    refine TargetAction.tensor_ext (k:=k) B (m:=m) ?_
    intro d x
    exact (parityOrdered_at (fun i => ⟨d i,x i⟩)).trans (TargetCoUnary.parity_at B d x).symm
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change parityOrdered m z.val = TargetCoUnary.parity B m z.val
  rw [e]

theorem canonical_source_pre_cut (l r a b : ℕ) (z : J ((l+r)+1)) :
    TensorProduct.map (TaylorCanonicalCut.F T l a) (TaylorCanonicalCut.F T r b) (SourcePair.fixedCut (asFixed o (l+r) z)) =
      TensorProduct.map ((TaylorCanonicalCut.F T l a).comp (asFixed o l)) (TaylorCanonicalCut.F T r b) (inputLeftFixed l r z) +
      TensorProduct.map ((TaylorCanonicalCut.F T l a).comp (TargetInvariant.parityFixed B l))
        ((TaylorCanonicalCut.F T r b).comp (asFixed o r)) (inputRightFixed l r z) := by
  rw [← source_parity_same]
  have h := congrArg (TensorProduct.map (TaylorCanonicalCut.F T l a) (TaylorCanonicalCut.F T r b))
    (fixed_binary_deconcat (l:=l) (r:=r) o z)
  rw [map_add] at h
  have eL := TensorProduct.map_map (TaylorCanonicalCut.F T l a) (TaylorCanonicalCut.F T r b)
    (asFixed o l) (LinearMap.id : J r →ₗ[k] J r) (inputLeftFixed l r z)
  have eR := TensorProduct.map_map (TaylorCanonicalCut.F T l a) (TaylorCanonicalCut.F T r b)
    (parityFixed l) (asFixed o r) (inputRightFixed l r z)
  rw [LinearMap.comp_id] at eL
  exact h.trans (congrArg₂ (· + ·) eL eR)

#print axioms source_parity_same
#print axioms canonical_source_pre_cut
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
end
