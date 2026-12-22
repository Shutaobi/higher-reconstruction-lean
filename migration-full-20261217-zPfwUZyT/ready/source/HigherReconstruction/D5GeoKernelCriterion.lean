import HigherReconstruction.D5GeoOrbitSubmodule
import HigherReconstruction.PeifferNCCRCriterion

/-! The coefficient comparison on the kernel is sufficient. There is
no need for a second choice of a parameter via the singular section. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open HHPrimitive PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
open ResidueDual Series FixedPhi.Ordinary IsLocalRing
attribute [local instance] Series.isLocal Series.isNoetherian
universe u
variable {k : Type u} [Field k] {Λ Γ A : Type u} [Ring Λ] [Ring Γ] [Ring A]
  [Algebra k Λ] [Algebra k Γ] [Algebra k A]
  (W : HAdjoin.Data k Λ)
  (Z : HAdjoin.Data k Γ)
  [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0]
  (F : Pack k W.words.fragment.H0) (G : Pack k Z.words.fragment.H0)
  {P : ResidueDual.Chart k F.R} {Q : ResidueDual.Chart k G.R}
  {s : (balanced W).Choice} {r : (balanced Z).Choice}
  (p : ResidueDual.Chart.Duality F.chart P (Kernel.actions s))
  (q : ResidueDual.Chart.Duality G.chart Q (Kernel.actions r))
  (u₁ : (balanced W).Choice) (u₂ : (balanced Z).Choice)
  (D : Pack k A) (α : W.words.fragment.H0 ≃ₐ[k] A)
  (δ : Z.words.fragment.H0 ≃ₐ[k] A)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 7500


variable {T U : Type u} [CommRing T] [CommRing U]
  [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ] [IsLocalRing T]
  [Algebra k U] [Algebra U Γ] [IsScalarTower k U Γ] [IsLocalRing U]
  [Nontrivial Λ] [Nontrivial Γ]
  [Module.Finite T Λ] [Module.Finite U Γ]
  [IsNoetherianRing T] [IsAdicComplete (maximalIdeal T) T]
  (a : Inputs W T) (b : Inputs Z U)
  (roots : Block.RootCondition k)
  (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
  (res' : Function.Surjective (algebraMap k (U ⧸ maximalIdeal U)))
  (cos : COS.HasEnvelope a.transfer.M a.transfer.m)

include a b roots res res' cos in
theorem kernel_full (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0) :
    fullOver W Z φ ↔ EqualCyclic W Z φ F G p q u₁ u₂ := by
  haveI : Module.Finite T W.words.fragment.H0 := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ T W.words.fragment.boundaries).toLinearMap
    (Ideal.Quotient.mkₐ_surjective T W.words.fragment.boundaries)
  exact (full_iff_window W Z φ (Adjoined.three W T p a roots res)
    (Adjoined.three Z U q b roots res') roots T res cos).trans
      (first_pack W Z φ F G p q u₁ u₂)

include a b roots res res' cos in
theorem kernel_marked (β : A ≃ₐ[k] A) :
    move D β (line W F p u₁ D α) = line Z G q u₂ D δ ↔
      fullOver W Z ((α.trans β).trans δ.symm) :=
  (move_line W Z F G p q u₁ u₂ D α δ β).trans
    ((transport W Z F G p q u₁ u₂ D α δ β).trans
      (kernel_full W Z F G p q u₁ u₂ a b roots res res' cos _).symm)

include a b roots res res' cos in
theorem kernel_orbit :
    line Z G q u₂ D δ ∈ family D (line W F p u₁ D α) ↔
      ∃ φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0, fullOver W Z φ :=
  (in_family W Z F G p q u₁ u₂ D α δ).trans
    ((orbit_iff W Z F G p q u₁ u₂ D α δ).trans
      (exists_congr fun φ => (kernel_full W Z F G p q u₁ u₂ a b roots res res' cos φ).symm))

end First
end HigherReconstruction.D5Contact.Formal.Geometry
