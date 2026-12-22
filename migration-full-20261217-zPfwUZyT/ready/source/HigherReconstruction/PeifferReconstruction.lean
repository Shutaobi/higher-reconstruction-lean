import HigherReconstruction.PeifferPresentation

/-!
# Full reconstruction over the very same φ
The external geometric input is still visible: specified coefficient identifications,
the duality frame (or zero coefficient), and the d=3 simple Ext and transfer inputs.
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
variable (a₃ : COS.ThreeData (presentation W)) (b₃ : COS.ThreeData (presentation Z))
  (roots : Block.RootCondition k)
  (B : Type u) [CommRing B] [Algebra k B] [Algebra B W.words.fragment.H0]
  [IsScalarTower k B W.words.fragment.H0] [IsNoetherianRing B] [Module.Finite B W.words.fragment.H0]
  [IsLocalRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
  (residue : Function.Surjective (algebraMap k (B ⧸ IsLocalRing.maximalIdeal B)))
  (cos : COS.HasEnvelope a₃.M a₃.m)

variable {M N C D : Type u} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C W.words.fragment.H0 M} {b : FixedPhi.Actions k D Z.words.fragment.H0 N}
  {s : (balanced W).Choice} {r : (balanced Z).Choice}
  (p : Coefficients (balanced W) s a) (q : Coefficients (balanced Z) r b)



include a₃ b₃ roots residue cos in
theorem full_cyclic
    {O R ι₀ : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Ring R] [Algebra O R] [Module O N] [Fintype ι₀]
    (frame : FixedPhi.DualFrame b O R ι₀) (c : FixedPhi.Change a b φ)
    (u : (balanced W).Choice) (v : (balanced Z).Choice) :
    fullOver W Z φ ↔
      c.transportEquiv '' FixedPhi.cyclic C (a.kappa (p.cycle u)) =
        FixedPhi.cyclic D (b.kappa (q.cycle v)) :=
  (full_iff_window W Z φ a₃ b₃ roots B residue cos).trans
    (window_cyclic W Z φ p q frame c u v)

include a₃ b₃ roots residue cos in
theorem full_zero [Subsingleton N] (c : FixedPhi.Change a b φ)
    (u : (balanced W).Choice) (v : (balanced Z).Choice) :
    fullOver W Z φ ∧
      c.transportEquiv '' FixedPhi.cyclic C (a.kappa (p.cycle u)) =
        FixedPhi.cyclic D (b.kappa (q.cycle v)) := by
  obtain ⟨h,e⟩ := window_zero W Z φ p q c u v
  exact ⟨(full_iff_window W Z φ a₃ b₃ roots B residue cos).mpr h,e⟩

#print axioms full_cyclic
#print axioms full_zero
end Adjoined
end HigherReconstruction.PeifferBar

