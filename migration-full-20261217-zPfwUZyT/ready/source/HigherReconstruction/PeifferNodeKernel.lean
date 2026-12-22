import HigherReconstruction.PeifferNodeScalar
import Mathlib.RingTheory.Flat.Basic

/-! # A base-changed kernel with a formula on all generative sections -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Change
open TensorProduct
universe u
variable {D R L N V W : Type u} [CommRing D] [CommRing R]
  [AddCommGroup L] [Module D L] [AddCommGroup N] [Module R N]
  [AddCommGroup V] [Module D V] [AddCommGroup W] [Module D W]
  (p : D →+* R) (f : L →ₛₗ[p] N)
  (i : L →ₗ[D] V) (d : V →ₗ[D] W)

def Identifies : Prop :=
  letI : Algebra D R := p.toAlgebra
  ∃ e : N ≃ₗ[R] LinearMap.ker (d.baseChange R),
    ∀ (r : R) (l : L), (e (r • f l)).val = r ⊗ₜ[D] (i l)

theorem identifies (h : Identified p f) (hi : Function.Injective i)
    (ex : Function.Exact i d) (fl : letI : Algebra D R := p.toAlgebra; Module.Flat D R) :
    Identifies p f i d := by
  letI : Algebra D R := p.toAlgebra
  haveI : Module.Flat D R := fl
  obtain ⟨e,he⟩ := h
  have a : Function.Injective (i.baseChange R) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M:=R) i hi
  have b : Function.Exact (i.baseChange R) (d.baseChange R) := Module.Flat.lTensor_exact R ex
  let j := (i.baseChange R).codRestrict (LinearMap.ker (d.baseChange R))
    (fun z => (b _).mpr ⟨z,rfl⟩)
  have bj : Function.Bijective j := by
    refine ⟨fun _ _ h => a (congrArg Subtype.val h),?_⟩
    intro y
    obtain ⟨x,hx⟩ := (b y.val).mp y.property
    exact ⟨x,Subtype.ext hx⟩
  refine ⟨e.symm.trans (LinearEquiv.ofBijective j bj),fun r l => ?_⟩
  rw [LinearEquiv.trans_apply,←he,e.symm_apply_apply]
  exact LinearMap.baseChange_tmul i r l

#print axioms identifies
end HigherReconstruction.ResidueDual.Node.Change

