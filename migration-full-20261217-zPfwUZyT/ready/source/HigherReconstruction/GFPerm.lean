import HigherReconstruction.GFHead

/-!
# An arbitrary algebra automorphism determines a permutation of vertex characters
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Relabel
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]
set_option maxHeartbeats 1800000
open Vanish Length
variable {D : Diagram (0 : Weyl.Vec K) B} (p : Presented D)



variable (α : B ≃ₐ[K] B)

theorem permutes :
    ∃ σ : Equiv.Perm V, ∀ i j, χ p j (α (D.E i)) = if j = σ i then 1 else 0 := by
  choose f hf using fun i => all_characters p ((χ p i).comp α.toAlgHom)
  have inj : Function.Injective f := by
    intro i j h
    apply distinct p
    apply AlgHom.ext
    intro y
    obtain ⟨x,rfl⟩ := α.surjective y
    exact DFunLike.congr_fun ((hf i).trans ((congrArg (χ p) h).trans (hf j).symm)) x
  let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨π.symm,fun i j => ?_⟩
  have h : χ p j (α (D.E i)) = χ p (f j) (D.E i) := DFunLike.congr_fun (hf j) _
  rw [h,χ_e]
  exact if_congr (π.apply_eq_iff_eq_symm_apply) rfl rfl

#print axioms permutes
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Relabel

