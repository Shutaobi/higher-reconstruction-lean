import HigherReconstruction.DiagonalBRTVLiteralPeriodicUncutToCappedChain31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceAug31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicUncutAugQuasi31

/-! The actual projection to the original Coker cap commutes with the
actual augmentations to that same original stalk. At degree zero the
projection and the cap augmentation use opposite casts on the same
unchanged row; the other target terms are subsingleton. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita BoundedCoh DiagonalTower SYStalk
universe u

private theorem uncutAugChain_eq_of_app31 {R : Type u} [CommRing R]
    {X Y : Cochain.{u,u} R} {f g : Chain X Y}
    (h : ∀ (i : ℤ) (x : X.X i), f.app i x = g.app i x) : f = g := by
  have he : f.app = g.app := funext fun i => LinearMap.ext (h i)
  cases f
  cases g
  cases he
  rfl

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool)

theorem actualLiteralFreeSourceUncutToCapped_aug_comp31 (n : ℕ) :
    Chain.comp (actualLiteralFreeSourceCappedAug31 s Q a initial n)
        (actualLiteralFreeSourceUncutToCappedChain31 s Q a initial n) =
      actualLiteralFreeSourceUncutAug31 s Q a initial := by
  apply uncutAugChain_eq_of_app31
  intro i x
  let M := actualLiteralConnectingCokerAt31 s Q initial 0
  by_cases hi : i = 0
  · subst i
    let T := actualLiteralFreeSourceRows31 s Q a initial
    let C := actualLiteralFreeSourceCap31 s Q a initial n
    let p := actualLiteralFreeSourceCapIndexProjection31 s Q a initial n
    let b : (T.term 0).M →ₗ[R] M.M := actualLiteralFreeSliceProj31 s Q initial 0
    let e := actualNativeNegativeNatCutTerm_le31 T n C 0 (Nat.zero_le n)
    change b (actualNativeNegativeCohCast31 e
        (actualNativeNegativeNatCutProjection31 T n C p 0 x)) = b x
    exact congrArg (fun z : (T.term 0).M => b z)
      (actualNativeNegativeNatCutProjection_le_read31 T n C p 0 (Nat.zero_le n) x)
  · exact @Subsingleton.elim _ (StalkComplex.nonzero_degree_trivial M i hi) _ _

#print axioms actualLiteralFreeSourceUncutToCapped_aug_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
