import HigherReconstruction.PeifferARMap

/-! # The finite free residue chart supplies finite generators over A
The scalar map need not act centrally on all of A; we only use the 
compatibility on this coefficient module.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual
universe u

theorem finite_of_cover {D A X Y : Type u} [Ring D] [Ring A]
    [AddCommGroup X] [Module D X] [Module.Finite D X]
    [AddCommGroup Y] [Module A Y] (g : D →+* A) (f : X →+ Y)
    (onto : Function.Surjective f) (compat : ∀ d x, f (d • x) = g d • f x) :
    Module.Finite A Y := by
  obtain ⟨v,hv,span⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R:=D) (M:=X))
  refine ⟨Submodule.fg_def.mpr ⟨f '' v,hv.image f,top_unique ?_⟩⟩
  intro y hy
  clear hy
  obtain ⟨x,rfl⟩ := onto y
  have hx : x ∈ Submodule.span D v := by rw [span]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem w hw => exact Submodule.subset_span (Set.mem_image_of_mem _ hw)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul d a _ ha => rw [compat]; exact Submodule.smul_mem _ (g d) ha

namespace Parameter
variable {k A R : Type u} [Field k] [Ring A] [Algebra k A]
  [Ring R] [Algebra (O k) R] [Algebra k R] [IsScalarTower k (O k) R]
  (F : Parameter k A R)

include F in
theorem omega_finite : Module.Finite (O k) (Omega k R) := by
  classical
  let e : (F.I → O k) ≃ₗ[O k] (R →ₗ[O k] O k) := F.basis.constr (O k)
  let a := e.trans (Omega.dualO F.basis).symm
  exact Module.Finite.of_surjective a.toLinearMap a.surjective

theorem left_parameter (c : O k) (x : Omega k R) :
    F.actions.left (F.g c) x = c • x :=
  congrArg (fun y => Omega.left y x) (F.scalar c)

#print axioms omega_finite
#print axioms finite_of_cover
end Parameter
end HigherReconstruction.ResidueDual

