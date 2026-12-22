import HigherReconstruction.PeifferOmegaTransport
import HigherReconstruction.PeifferReconstruction

/-! # The actual Čech dual in both the first-window and full dg criteria -/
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
  (loc : Parameter.LocalMap F G φ)
  [IsLocalRing (O k)] [IsNoetherianRing (O k)]
  {s : (balanced W).Choice} {r : (balanced Z).Choice}
  (p : Coefficients (balanced W) s F.actions) (q : Coefficients (balanced Z) r G.actions)


theorem first_omega
    (u : (balanced W).Choice) (v : (balanced Z).Choice) :
    windowOver W Z φ ↔
      loc.change.transportEquiv '' FixedPhi.cyclic (Subring.center R) (F.actions.kappa (p.cycle u)) =
        FixedPhi.cyclic (Subring.center S) (G.actions.kappa (q.cycle v)) :=
  window_cyclic W Z φ p q G.dualFrame loc.change u v

variable (a₃ : COS.ThreeData (presentation W)) (b₃ : COS.ThreeData (presentation Z))
  (roots : Block.RootCondition k)
  (B : Type u) [CommRing B] [Algebra k B] [Algebra B W.words.fragment.H0]
  [IsScalarTower k B W.words.fragment.H0] [IsNoetherianRing B] [Module.Finite B W.words.fragment.H0]
  [IsLocalRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
  (residue : Function.Surjective (algebraMap k (B ⧸ IsLocalRing.maximalIdeal B)))
  (cos : COS.HasEnvelope a₃.M a₃.m)


include a₃ b₃ roots residue cos in
theorem full_omega
    (u : (balanced W).Choice) (v : (balanced Z).Choice) :
    fullOver W Z φ ↔
      loc.change.transportEquiv '' FixedPhi.cyclic (Subring.center R) (F.actions.kappa (p.cycle u)) =
        FixedPhi.cyclic (Subring.center S) (G.actions.kappa (q.cycle v)) :=
  (full_iff_window W Z φ a₃ b₃ roots B residue cos).trans
    (first_omega W Z φ F G loc p q u v)

#print axioms first_omega
#print axioms full_omega
end Adjoined
end HigherReconstruction.PeifferBar

