import HigherReconstruction.PeifferARCriterion
import HigherReconstruction.PeifferStepIso

/-! # No prescribed local map: the ordinary algebra isomorphism alone transports the class -/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

open HHPrimitive PeifferLinear PeifferBridge TwoTerm
namespace Adjoined
variable {Λ Γ : Type u} [Ring Λ] [Ring Γ] [Algebra k Λ] [Algebra k Γ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
variable (Z : HAdjoin.Data k Γ) [Nontrivial Z.words.fragment.H0]
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)

open ResidueDual
variable {R S : Type u} [Ring R] [Ring S] [Algebra (O k) R] [Algebra (O k) S]
  [Algebra k R] [Algebra k S] [IsScalarTower k (O k) R] [IsScalarTower k (O k) S]
  (F : Parameter k W.words.fragment.H0 R) (G : Parameter k Z.words.fragment.H0 S)
  {P : ResidueDual.Chart k R} {Q : ResidueDual.Chart k S}
  [IsLocalRing (O k)] [IsNoetherianRing (O k)]
  {s : (balanced W).Choice} {r : (balanced Z).Choice}
  (p : ResidueDual.Chart.Duality F P (Kernel.actions s)) (q : ResidueDual.Chart.Duality G Q (Kernel.actions r))


theorem first_intrinsic
    (u : (balanced W).Choice) (v : (balanced Z).Choice) :
    windowOver W Z φ ↔
      (F.intrinsic G φ).change.transportEquiv '' FixedPhi.cyclic (Subring.center R) (F.actions.kappa (p.coefficients.cycle u)) =
        FixedPhi.cyclic (Subring.center S) (G.actions.kappa (q.coefficients.cycle v)) :=
  first_omega W Z φ F G (F.intrinsic G φ) p.coefficients q.coefficients u v

variable (a₃ : COS.ThreeData (presentation W)) (b₃ : COS.ThreeData (presentation Z))
  (roots : Block.RootCondition k)
  (B : Type u) [CommRing B] [Algebra k B] [Algebra B W.words.fragment.H0]
  [IsScalarTower k B W.words.fragment.H0] [IsNoetherianRing B] [Module.Finite B W.words.fragment.H0]
  [IsLocalRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
  (residue : Function.Surjective (algebraMap k (B ⧸ IsLocalRing.maximalIdeal B)))
  (cos : COS.HasEnvelope a₃.M a₃.m)


include a₃ b₃ roots residue cos in
theorem full_intrinsic
    (u : (balanced W).Choice) (v : (balanced Z).Choice) :
    fullOver W Z φ ↔
      (F.intrinsic G φ).change.transportEquiv '' FixedPhi.cyclic (Subring.center R) (F.actions.kappa (p.coefficients.cycle u)) =
        FixedPhi.cyclic (Subring.center S) (G.actions.kappa (q.coefficients.cycle v)) :=
  (full_iff_window W Z φ a₃ b₃ roots B residue cos).trans
    (first_intrinsic W Z φ F G p q u v)

#print axioms first_intrinsic
#print axioms full_intrinsic
end Adjoined
end HigherReconstruction.PeifferBar

