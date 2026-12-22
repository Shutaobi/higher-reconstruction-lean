import HigherReconstruction.DiagonalSection31CFOriginalA8CornerLabelPatch31
import Mathlib.Topology.Neighborhoods

/-! The genuine overlap maps two coordinates of the same interior
point in the same given corner atlas. Their germs into the original
first-aerial normalization agree by the orbit and chart reads, not
by postulating equality of their phase determinants. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Filter Topology

variable {b n : ℕ}

theorem cf31OriginalA8_samePointOverlapGerm31
    {X : Type*} [TopologicalSpace X] (j : cf31OriginalOpenOrbit b n → X)
    (V₁ V₂ : Set X) (C₁ C₂ : Finset (Slot b n))
    (W₁ : Set (cf31A8CornerSector C₁)) (W₂ : Set (cf31A8CornerSector C₂))
    (c₁ : V₁ ≃ₜ W₁) (c₂ : V₂ ≃ₜ W₂) (f₁ f₂ t : Chart ℝ b n → Chart ℝ b n)
    (p₁ : CF31OriginalA8CornerLabelPatch j V₁ C₁ W₁ c₁ f₁)
    (p₂ : CF31OriginalA8CornerLabelPatch j V₂ C₂ W₂ c₂ f₂)
    (U : Set (Chart ℝ b n)) (hU : IsOpen U) {y : Chart ℝ b n} (hy : y ∈ U)
    (hsub : U ⊆ p₁.domain)
    (hmem : ∀ z : U, j (p₁.orbit ⟨z.val, hsub z.property⟩) ∈ V₂)
    (htransition : ∀ z : U,
      t z.val = (c₂ ⟨j (p₁.orbit ⟨z.val, hsub z.property⟩), hmem z⟩).val.val)
    (hsecond : ∀ z : U, t z.val ∈ p₂.domain)
    (hj : Function.Injective j) :
    f₁ =ᶠ[𝓝 y] f₂ ∘ t := by
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ U := hU.mem_nhds hy
  refine Filter.Eventually.mono hnear fun z hz => ?_
  let u : U := ⟨z, hz⟩
  let v₁ : p₁.domain := ⟨u.val, hsub u.property⟩
  let v₂ : p₂.domain := ⟨t u.val, hsecond u⟩
  let q₁ := p₁.orbit v₁
  let q₂ := p₂.orbit v₂
  let x₁ : V₂ := ⟨j q₁, hmem u⟩
  let x₂ : V₂ := ⟨j q₂, p₂.neighborhood_subset (p₂.orbit_mem v₂)⟩
  have h₁ : (c₂ x₁).val.val = t z := (htransition u).symm
  have h₂ : (c₂ x₂).val.val = t z := p₂.chart v₂
  have he : c₂ x₁ = c₂ x₂ := Subtype.ext (Subtype.ext (h₁.trans h₂.symm))
  have hpoint : j q₁ = j q₂ :=
    congrArg (fun x : V₂ => x.val) (c₂.injective he)
  have hq : q₁ = q₂ := hj hpoint
  let χ := cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)
  have hnormal : (χ q₁).val = (χ q₂).val :=
    congrArg (fun q : cf31OriginalOpenOrbit b n => (χ q).val) hq
  exact (p₁.coord v₁).symm.trans (hnormal.trans (p₂.coord v₂))

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_samePointOverlapGerm31
