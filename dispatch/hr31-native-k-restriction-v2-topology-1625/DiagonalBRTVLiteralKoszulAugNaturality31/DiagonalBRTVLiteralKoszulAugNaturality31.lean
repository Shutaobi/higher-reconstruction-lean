import HigherReconstruction.DiagonalBRTVLiteralKoszulMap31
import HigherReconstruction.DiagonalBRTVLiteralKoszulAugmentation31

/-! An honest naturality square in the same fibre, before taking any
localization or transporting through any quotient equivalence. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita DiagonalTower BoundedCoh
open SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
variable (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)
set_option maxHeartbeats 800000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev literalKoszulCokStalkMap31 :
    Chain (literalKoszulCokStalk31 s Q).cochain (literalKoszulCokStalk31 s T).cochain :=
  restrictNativeChain31 s (SYStalk.StalkComplex.morphism (s.onLiteralClosedCoker31 x))

theorem literalKoszulAugNaturality31 (i : ℤ) (z : (literalKoszulComplex31 Q).cochain.X i) :
    (literalKoszulAugChain31 s T).app i ((literalKoszulChain31 x).app i z) =
      (literalKoszulCokStalkMap31 s x).app i ((literalKoszulAugChain31 s Q).app i z) := by
  by_cases hi : i=0
  · subst i
    change literalKoszulAugMap31 s T 0 (literalKoszulMap31 x 0 z) =
      s.onLiteralClosedCoker31 x (literalKoszulAugMap31 s Q 0 z)
    rw [literalKoszulAugMap_zero31,literalKoszulMap_even_read31,literalKoszulAugMap_zero31]
    exact (s.onLiteralClosedCoker_mk31 x (literalKoszulZero31 Q z)).symm
  · letI : Subsingleton ((literalKoszulCokStalk31 s T).cochain.X i) :=
      SYStalk.StalkComplex.nonzero_degree_trivial (s.entryCok T.down) i hi
    exact Subsingleton.elim _ _

private theorem augmentationChain_app_injective31 {D E : Cochain.{u,u} (P k I)}
    {f g : Chain D E} (h : f.app = g.app) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have e : f = g := h
      subst g
      rfl

/-- The square is an equality of actual chain maps rather than only
the equality read on degree zero. -/
theorem literalKoszulAugNaturality_chain31 :
    Chain.comp (literalKoszulAugChain31 s T) (literalKoszulChain31 x) =
      Chain.comp (literalKoszulCokStalkMap31 s x) (literalKoszulAugChain31 s Q) := by
  have h :
      (Chain.comp (literalKoszulAugChain31 s T) (literalKoszulChain31 x)).app =
        (Chain.comp (literalKoszulCokStalkMap31 s x) (literalKoszulAugChain31 s Q)).app :=
    funext fun i => LinearMap.ext (literalKoszulAugNaturality31 s x i)
  exact augmentationChain_app_injective31 h

#print axioms literalKoszulCokStalkMap31
#print axioms literalKoszulAugNaturality31
#print axioms literalKoszulAugNaturality_chain31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
