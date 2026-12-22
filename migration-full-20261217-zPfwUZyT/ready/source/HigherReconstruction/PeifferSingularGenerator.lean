import HigherReconstruction.PeifferAddGenerator
import HigherReconstruction.PeifferStableMap
import HigherReconstruction.HHPeriodSummand

/-! # In the singularity category M generates, not just T⊕M -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
open Periodic
universe u v
variable {T : Type u} [CommRing T] {O : Type v} {D : Cat.{u} O}
  {Γ : ∀ (U : Type u) [AddCommGroup U] [Module T U] [Module.Finite T U], O}

namespace ExactImage
attribute [local instance] Cat.finite_prod

variable [IsNoetherianRing T] (F : ExactImage T D Γ)
    (sh : D.Shifts) (co : D.Cones) (cover : Covers T D Γ) (z : D.IsZero (Γ T))
    (M : Type u) [AddCommGroup M] [Module T M] [Module.Finite T M]
    (gd : ThreeBound T (Module.End T (T × M))ᵐᵒᵖ)

include F sh co cover z gd in
theorem singular : D.Generator (Γ M) := by
  have full := F.generates (Standard.C T M) sh co gd cover
  let e := Cat.drop_free (R:=T) D Γ M z (fun i p hi hp he => by
    obtain ⟨c,t⟩ := F.seq i p hi hp he
    exact ⟨_,_,c,t⟩)
  intro P th h
  exact full P th (th.split e.grade e.cog e.left h)

#print axioms singular
end ExactImage
end HigherReconstruction.FiniteQuotient

