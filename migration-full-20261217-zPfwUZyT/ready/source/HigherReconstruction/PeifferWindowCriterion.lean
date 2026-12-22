import HigherReconstruction.PeifferWindowPath
import HigherReconstruction.PeifferLocalCriterion

/-! # The two retained labels and the cyclic class criterion for the literal first window -/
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

theorem window_fixed (ψ : LinearMap.ker (balanced W).bd → LinearMap.ker (balanced Z).bd) :
    windowBoth W Z φ ψ ↔ ∃ f : FixedPhi.FirstIso (minimal p s) (minimal q r),
      f.h0 = φ ∧ ∀ m, q.e.symm (f.unary.e (p.e m)) = ψ m :=
  (window_both_iff W Z φ ψ).trans (Labelled.direct_both p q φ ψ)

theorem window_cyclic
    {O R ι₀ : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Ring R] [Algebra O R] [Module O N] [Fintype ι₀]
    (frame : FixedPhi.DualFrame b O R ι₀) (c : FixedPhi.Change a b φ)
    (u : (balanced W).Choice) (v : (balanced Z).Choice) :
    windowOver W Z φ ↔
      c.transportEquiv '' FixedPhi.cyclic C (a.kappa (p.cycle u)) =
        FixedPhi.cyclic D (b.kappa (q.cycle v)) :=
  (window_path_iff W Z φ).trans (Labelled.local_cyclic p q φ frame c u v)

theorem window_zero [Subsingleton N] (c : FixedPhi.Change a b φ)
    (u : (balanced W).Choice) (v : (balanced Z).Choice) :
    windowOver W Z φ ∧
      c.transportEquiv '' FixedPhi.cyclic C (a.kappa (p.cycle u)) =
        FixedPhi.cyclic D (b.kappa (q.cycle v)) := by
  obtain ⟨h,t⟩ := Labelled.zero_cyclic p q φ c u v
  exact ⟨(window_path_iff W Z φ).mpr h,t⟩

#print axioms window_fixed
#print axioms window_cyclic
#print axioms window_zero
end Adjoined
end HigherReconstruction.PeifferBar

