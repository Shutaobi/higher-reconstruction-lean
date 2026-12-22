import HigherReconstruction.PeifferBarCutEdge
import HigherReconstruction.PeifferBarTransport

/-!
# The two prescribed labels on the actual h-adjoined good cuts

The left side mentions actual dg paths and their actual cohomological
maps. On the right kappa can be computed using independently chosen
sections in the balanced word model, with either suspension convention.
-/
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

variable {M N C D : Type u} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C W.words.fragment.H0 M} {b : FixedPhi.Actions k D Z.words.fragment.H0 N}
  {s : (balanced W).Choice} {r : (balanced Z).Choice}
  (p : Coefficients (balanced W) s a) (q : Coefficients (balanced Z) r b)

theorem cut_fixed (cos : COS.HasEnvelope (Labelled.model p) (Labelled.unital p))
    (ψ : LinearMap.ker (balanced W).bd → LinearMap.ker (balanced Z).bd) :
    cutBoth W Z φ ψ ↔ ∃ f : FixedPhi.FirstIso (minimal p s) (minimal q r),
      f.h0 = φ ∧ ∀ m, q.e.symm (f.unary.e (p.e m)) = ψ m :=
  (cut_both_iff W Z φ ψ).trans (Labelled.both_iff p q φ cos ψ)

theorem cut_cyclic [Finite (MaximalSpectrum D)]
    (cos : COS.HasEnvelope (Labelled.model p) (Labelled.unital p))
    (h : FixedPhi.EndScalars b) (c : FixedPhi.Change a b φ)
    (u : (balanced W).Choice) (v : (balanced Z).Choice) :
    COS.Over (cutLabel W Z φ) (cutSide W) (cutSide Z) ↔
      c.transportEquiv '' FixedPhi.cyclic C (a.kappa (p.cycle u)) =
        FixedPhi.cyclic D (b.kappa (q.cycle v)) :=
  (cut_path_iff W Z φ).trans (Labelled.cyclic_iff p q φ cos h c u v)

#print axioms cut_fixed
#print axioms cut_cyclic
end Adjoined
end HigherReconstruction.PeifferBar

