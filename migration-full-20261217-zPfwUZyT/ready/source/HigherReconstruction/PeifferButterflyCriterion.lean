import HigherReconstruction.PeifferButterflySpan

/-!
# Direct fixed-label criterion for actual two-term dg algebras

This file removes the enveloping adjunction from the two-term theorem.
The graph quotient gives a strict two-arrow span, including the odd map,
with no additional assumptions beyond the input labels.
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


open HHPrimitive PeifferLinear PeifferBridge TwoTerm HHBarMap.DGSide
namespace Labelled
variable {A B M N C D : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [Nontrivial A] [Nontrivial B]
  [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C A M} {b : FixedPhi.Actions k D B N}
  {Λ Γ U V : Type u} [Ring Λ] [Ring Γ] [Algebra k Λ] [Algebra k Γ]
  [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]
  {X : Extension k A Λ U} {Y : Extension k B Γ V}
  {s : X.Choice} {r : Y.Choice}
  (p : Coefficients X s a) (q : Coefficients Y r b) (φ : A ≃ₐ[k] B)

theorem direct_both (ψ : LinearMap.ker X.bd → LinearMap.ker Y.bd) :
    Both φ ψ ↔ ∃ f : FixedPhi.FirstIso (minimal p s) (minimal q r),
      f.h0 = φ ∧ ∀ m, q.e.symm (f.unary.e (p.e m)) = ψ m := by
  constructor
  · rintro ⟨z,h,l⟩
    obtain ⟨f,hf,g⟩ := from_path p q φ z h
    exact ⟨f,hf,fun m => (Edges.kernel_bij Y).1 ((g m).trans (l m).symm)⟩
  · rintro ⟨f,rfl,g⟩
    have eq : ψ = ⇑(Butterfly.kernelMap p q f) := funext fun m => (g m).symm
    rw [eq]
    exact Butterfly.specified p q f

theorem direct_first :
    COS.Over φ (Kernel.algebra X) (Kernel.algebra Y) ↔
      ∃ f : FixedPhi.FirstIso (minimal p s) (minimal q r), f.h0 = φ := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨f,hf,_⟩ := from_path p q φ z h
    exact ⟨f,hf⟩
  · rintro ⟨f,rfl⟩
    exact (Butterfly.span p q f).over

include p q in
theorem compress (h : COS.Over φ (Kernel.algebra X) (Kernel.algebra Y)) :
    ∃ S : COS.Span φ (Kernel.algebra X) (Kernel.algebra Y),
      ∃ f : FixedPhi.FirstIso (minimal p s) (minimal q r), f.h0 = φ ∧
      ∀ m, Edges.kernelClass Y (q.e.symm (f.unary.e (p.e m))) =
        S.zigzag.equiv ((-2:ℤ)+1) (Edges.kernelClass X m) := by
  obtain ⟨f,rfl⟩ := (direct_first p q φ).mp h
  exact ⟨Butterfly.span p q f,f,rfl,Butterfly.odd p q f⟩

theorem direct_cyclic [Finite (MaximalSpectrum D)]
    (h : FixedPhi.EndScalars b) (c : FixedPhi.Change a b φ)
    (u : X.Choice) (v : Y.Choice) :
    COS.Over φ (Kernel.algebra X) (Kernel.algebra Y) ↔
      c.transportEquiv '' FixedPhi.cyclic C (a.kappa (p.cycle u)) =
        FixedPhi.cyclic D (b.kappa (q.cycle v)) := by
  rw [same_cyclic p s u,same_cyclic q r v,direct_first p q φ]
  exact FixedPhi.first_criterion h c _ _

theorem direct_dual [Finite (MaximalSpectrum D)]
    {O R ι₀ : Type u} [CommRing O] [Ring R] [Algebra O R] [Module O N] [Fintype ι₀]
    (frame : FixedPhi.DualFrame b O R ι₀) (c : FixedPhi.Change a b φ)
    (u : X.Choice) (v : Y.Choice) :
    COS.Over φ (Kernel.algebra X) (Kernel.algebra Y) ↔
      c.transportEquiv '' FixedPhi.cyclic C (a.kappa (p.cycle u)) =
        FixedPhi.cyclic D (b.kappa (q.cycle v)) :=
  direct_cyclic p q φ frame.endScalars c u v

#print axioms direct_both
#print axioms direct_first
#print axioms compress
#print axioms direct_cyclic
#print axioms direct_dual
end Labelled
end HigherReconstruction.PeifferBar

