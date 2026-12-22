import HigherReconstruction.PeifferButterflyActions

/-!
# The kernel graph and the two induced isomorphisms

The diagonal graph is the entire kernel. In particular the second
projection reads the *given* odd map in the *given* coordinates.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Butterfly
open PeifferLinear PeifferBridge TwoTerm
universe u
variable {k A B Λ Γ U V : Type u} [Field k]
  [Ring A] [Ring B] [Ring Λ] [Ring Γ] [Algebra k A] [Algebra k B] [Algebra k Λ] [Algebra k Γ]
  [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]
  {X : Extension k A Λ U} {Y : Extension k B Γ V}

variable {M N C D : Type u} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C A M} {b : FixedPhi.Actions k D B N}
  {s : X.Choice} {r : Y.Choice}
  (p : Coefficients X s a) (q : Coefficients Y r b)
  (f : FixedPhi.FirstIso (minimal p s) (minimal q r))

def diagonal (m : M) : LinearMap.ker (middle p q f).bd :=
  ⟨(ι p m,ι q (f.unary.e m)),(δ_zero p q f _).2 ⟨m,rfl,rfl⟩⟩

theorem diagonal_bij : Function.Bijective (diagonal p q f) := by
  constructor
  · intro m n e
    apply p.e.symm.injective
    exact Subtype.ext (congrArg (fun z => z.val.1) e)
  · rintro ⟨u,hu⟩
    obtain ⟨m,a,b⟩ := (δ_zero p q f u).1 hu
    exact ⟨m,Subtype.ext (Prod.ext a b)⟩

theorem mapped_X (m : M) : (first p q f).onKernel (diagonal p q f m) = p.e.symm m := rfl

theorem mapped_Y (m : M) :
    (second p q f).onKernel (diagonal p q f m) = q.e.symm (f.unary.e m) := rfl

theorem bij_X : Function.Bijective (first p q f).onKernel :=
  (Function.Bijective.of_comp_iff _ (diagonal_bij p q f)).mp p.e.symm.bijective

theorem bij_Y : Function.Bijective (second p q f).onKernel :=
  (Function.Bijective.of_comp_iff _ (diagonal_bij p q f)).mp
    (q.e.symm.bijective.comp f.unary.e.bijective)

def kernelMap : LinearMap.ker X.bd ≃ₗ[k] LinearMap.ker Y.bd :=
  (p.e.trans (Fixed.odd f)).trans q.e.symm

theorem kernelMap_eq (z : LinearMap.ker (middle p q f).bd) :
    kernelMap p q f ((first p q f).onKernel z) = (second p q f).onKernel z := by
  obtain ⟨m,rfl⟩ := (diagonal_bij p q f).2 z
  rw [mapped_X,mapped_Y,kernelMap,LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

#print axioms diagonal_bij
#print axioms bij_X
#print axioms bij_Y
#print axioms kernelMap_eq
end HigherReconstruction.PeifferBar.Butterfly

