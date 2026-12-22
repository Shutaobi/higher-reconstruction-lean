import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleCollarScalarRead31
import Mathlib.Topology.Neighborhoods
import Mathlib.Tactic.Ring

/-! The remaining radial right-inverse point in the actual overlap with
an escaping face: fixed positive native radius, vanishing triple height.
Approximation takes place on the *same* moment-one half-ellipse and every
approximating tuple is witnessed on the *same* original compact carrier.
The positive ground-branch assumptions are exactly those of the collar. -/
noncomputable section
open Filter Topology
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

private theorem cf31COneTwoCollarValue_memOfStrict31 (j : Fin 2) (r u v : ℝ)
    (hr : 0 ≤ r) (hv : 0 ≤ v) (hstrict : r = 0 ∨ 0 < v)
    (hE : (2/3:ℝ)*u^2+2*v^2 = 1)
    (hQ : 0 < cf31COneTwoCollarRadicand31 r u v)
    (hD : 0 < cf31COneTwoCollarD31 j r u v) :
    cf31COneTwoCollarValue31 j (r,(u,v)) ∈ Set.range (cf31COneTwoNativeCollarRead31 j) := by
  obtain ⟨w,hX,hH,hD',hu,hr'⟩ := cf31COneTwoCollar_rightInverse31 j r u v hr hv hstrict hE hQ hD
  exact ⟨w,Prod.ext hX (Prod.ext hH (Prod.ext hD' (Prod.ext hu hr')))⟩

theorem cf31COneTwoCollar_adjacentRange31 (j : Fin 2) (r u : ℝ) (hr : 0 < r)
    (hE : (2/3:ℝ)*u^2 = 1) (hQ : 0 < cf31COneTwoCollarRadicand31 r u 0)
    (hD : 0 < cf31COneTwoCollarD31 j r u 0) :
    cf31COneTwoCollarValue31 j (r,(u,0)) ∈ Set.range (cf31COneTwoNativeCollarRead31 j) := by
  let a (t : ℝ) := 1-2*t^2
  let U (t : ℝ) := u*Real.sqrt (a t)
  let P (t : ℝ) : ℝ × (ℝ × ℝ) := (r,(U t,t))
  let F := cf31COneTwoCollarValue31 j ∘ P
  have ha : Continuous a := continuous_const.sub (continuous_const.mul (continuous_id.pow 2))
  have hU : Continuous U := continuous_const.mul (Real.continuous_sqrt.comp ha)
  have hP : Continuous P := continuous_const.prodMk (hU.prodMk continuous_id)
  have hF : Continuous F := (cf31COneTwoCollarValue_continuous31 j).comp hP
  have ea : a 0 = 1 := by norm_num [a]
  have eU : U 0 = u := by
    change u*Real.sqrt (a 0) = u
    rw [ea,Real.sqrt_one,mul_one]
  have ep : F 0 = cf31COneTwoCollarValue31 j (r,(u,0)) :=
    congrArg (fun p : ℝ × (ℝ × ℝ) => cf31COneTwoCollarValue31 j p)
      (Prod.ext rfl (Prod.ext eU rfl) : P 0 = (r,(u,0)))
  have hlim : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (cf31COneTwoCollarValue31 j (r,(u,0)))) := by
    rw [← ep]
    exact hF.continuousAt.continuousWithinAt
  let Q (t : ℝ) := cf31COneTwoCollarRadicand31 r (U t) t
  let D (t : ℝ) := cf31COneTwoCollarD31 j r (U t) t
  have hQc : Continuous Q := cf31COneTwoCollarRadicand_continuous31.comp hP
  have hDc : Continuous D := hF.snd.snd.fst
  have eQ₀ : 0 < Q 0 := by
    change 0 < cf31COneTwoCollarRadicand31 r (U 0) 0
    rw [eU]
    exact hQ
  have eD₀ : 0 < D 0 := by
    change 0 < cf31COneTwoCollarD31 j r (U 0) 0
    rw [eU]
    exact hD
  have ha₀ : 0 < a 0 := by rw [ea]; exact zero_lt_one
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have eA : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < a t :=
    nhdsWithin_le_nhds ((isOpen_Ioi.preimage ha).mem_nhds ha₀)
  have eQ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < Q t :=
    nhdsWithin_le_nhds ((isOpen_Ioi.preimage hQc).mem_nhds eQ₀)
  have eD : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < D t :=
    nhdsWithin_le_nhds ((isOpen_Ioi.preimage hDc).mem_nhds eD₀)
  have hwithin : ∀ᶠ t in 𝓝[>] (0:ℝ), F t ∈ Set.range (cf31COneTwoNativeCollarRead31 j) := by
    filter_upwards [hpos,eA,eQ,eD] with t ht htA htQ htD
    have hEt : (2/3:ℝ)*(U t)^2+2*t^2 = 1 := by
      change (2/3:ℝ)*(u*Real.sqrt (a t))^2+2*t^2 = 1
      rw [mul_pow,Real.sq_sqrt htA.le]
      calc
        _ = ((2/3:ℝ)*u^2)*(1-2*t^2)+2*t^2 := by unfold a; ring
        _ = _ := by rw [hE]; ring
    exact cf31COneTwoCollarValue_memOfStrict31 j r (U t) t hr.le ht.le (Or.inr ht) hEt htQ htD
  have h := mem_closure_of_tendsto hlim hwithin
  rwa [(cf31COneTwoNativeCollarRead_closedRange31 j).closure_eq] at h

/-- The full scalar range on this branch, including both actual boundary faces. -/
theorem cf31COneTwoCollarValue_memRange31 (j : Fin 2) (r u v : ℝ)
    (hr : 0 ≤ r) (hv : 0 ≤ v) (hE : (2/3:ℝ)*u^2+2*v^2 = 1)
    (hQ : 0 < cf31COneTwoCollarRadicand31 r u v)
    (hD : 0 < cf31COneTwoCollarD31 j r u v) :
    cf31COneTwoCollarValue31 j (r,(u,v)) ∈ Set.range (cf31COneTwoNativeCollarRead31 j) := by
  by_cases e : r = 0
  · exact cf31COneTwoCollarValue_memOfStrict31 j r u v hr hv (Or.inl e) hE hQ hD
  by_cases ev : v = 0
  · subst v
    have e0 : (2:ℝ)*0^2 = 0 := by norm_num
    rw [e0,add_zero] at hE
    exact cf31COneTwoCollar_adjacentRange31 j r u (lt_of_le_of_ne hr (Ne.symm e)) hE hQ hD
  · exact cf31COneTwoCollarValue_memOfStrict31 j r u v hr hv
      (Or.inr (lt_of_le_of_ne hv (Ne.symm ev))) hE hQ hD

#print axioms cf31COneTwoCollar_adjacentRange31
#print axioms cf31COneTwoCollarValue_memRange31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
