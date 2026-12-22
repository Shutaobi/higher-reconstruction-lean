import HigherReconstruction.FJBound

/-!
# Canonical regular cut and the induced residual projective bound
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {S M N F G X Y Z : Type u} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]


namespace Depth
variable [IsLocalRing S] {x : S}

def principalCut (reg : Function.Injective (fun y : S => x*y)) :
    Cut x (maximalIdeal S)
      (maximalIdeal S ⧸ Ideal.span {x} • (⊤: Submodule S (maximalIdeal S))) where
  i := LinearMap.lsmul S _ x
  p := Submodule.mkQ _
  inj := by
    intro y z h
    exact Subtype.ext (reg (congrArg Subtype.val h))
  onto := Submodule.mkQ_surjective _
  exactness := by
    intro z
    refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    rw [Submodule.ideal_span_singleton_smul,Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨y,_,e⟩ => ⟨y,e⟩,fun ⟨y,e⟩ => ⟨y,Submodule.mem_top,e⟩⟩
  mul := fun _ => rfl

theorem step_residue [IsNoetherianRing S] {n : ℕ} (hx : x ∈ maximalIdeal S)
    (h₂ : x ∉ maximalIdeal S * maximalIdeal S)
    (reg : Function.Injective (fun y : S => x*y)) (b : Bound S (n+1) (S ⧸ maximalIdeal S)) :
    letI := quotient_local hx
    Bound (S ⧸ Ideal.span {x}) n ((S ⧸ Ideal.span {x}) ⧸ maximalIdeal (S ⧸ Ideal.span {x})) := by
  letI := quotient_local hx
  letI := isNoetherianRing_of_surjective _ _ _ (hyperplane reg).onto
  exact (hyperplane reg).residue_drop
    (Y:=maximalIdeal S ⧸ Ideal.span {x} • (⊤: Submodule S (maximalIdeal S)))
    hx h₂ (principalCut reg) b

#print axioms step_residue
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

