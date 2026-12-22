import HigherReconstruction.JHInput

/-! # The exact chronological regular sequence on the same geometric End

The witness of `X.input.push.mcmEnd` stores the list backwards. We read
it as `[c,b,a]` without selecting three new elements. The actual
scalar injections run on Γ, Γ/aΓ, and Γ/(a,b)Γ respectively. The last
module quotient Γ/(a,b,c)Γ is nonzero.

Named consequence (not a native depth computation): for the same
finite nonzero Γ over the original Noetherian local R, Stacks 0AUI
makes these injections imply depth ≥ 3. If dim R = 3, Stacks 00LK
gives depth ≤ dim Supp Γ ≤ 3; Stacks 00NF is then exactly MCM.
No local-global-dimension or Calabi–Yau conclusion is asserted. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

open FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart

variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Fintype I] [IsLocalRing R] [IsDomain R]
  {E : Equation k I R}
local notation "Γ" => Module.End R (R × M)

theorem Evidence.actualOriginalEndRegularCuts (X : Evidence E M) :
    ∃ a b c : R, a ∈ maximalIdeal R ∧ b ∈ maximalIdeal R ∧ c ∈ maximalIdeal R ∧
      Function.Injective (fun g : Γ => a • g) ∧
      Function.Injective (fun y : Depth.level [a] Γ => b • y) ∧
      Function.Injective (fun y : Depth.level [b, a] Γ => c • y) ∧
      ∃ g : Γ, (Depth.part [c, b, a] Γ).mkQ g ≠ 0 := by
  letI : IsNoetherianRing R := noetherian E
  obtain ⟨l, hlen, hm, hreg⟩ := X.input.push.mcmEnd
  rcases l with _ | ⟨c, l⟩
  · simp at hlen
  rcases l with _ | ⟨b, l⟩
  · simp at hlen
  rcases l with _ | ⟨a, l⟩
  · simp at hlen
  rcases l with _ | ⟨x, l⟩
  swap
  · simp only [List.length_cons] at hlen
    omega
  have ha : Depth.Weak Γ [a] := (Depth.tail (Depth.tail hreg)).1
  have hb : Depth.Weak Γ [b, a] := (Depth.tail hreg).1
  have hc : Depth.Weak Γ [c, b, a] := hreg.1
  let e₀ : Γ ≃ₗ[R] Depth.level ([] : List R) Γ := Depth.openNil R Γ
  have hfirst : Function.Injective (fun g : Γ => a • g) := by
    intro f g hfg
    apply e₀.injective
    apply (Depth.cut a [] ha).regular
    calc
      a • e₀ f = e₀ (a • f) := (e₀.toLinearMap.map_smul a f).symm
      _ = e₀ (a • g) := congrArg (fun z : Γ => e₀ z) hfg
      _ = a • e₀ g := e₀.toLinearMap.map_smul a g
  obtain ⟨g, hg⟩ := hreg.2
  exact ⟨a, b, c, hm a (by simp), hm b (by simp), hm c (by simp), hfirst,
    (Depth.cut b [a] hb).regular, (Depth.cut c [b, a] hc).regular, g,
    fun he => hg ((Submodule.Quotient.mk_eq_zero _).mp he)⟩

#print axioms Evidence.actualOriginalEndRegularCuts
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
end
