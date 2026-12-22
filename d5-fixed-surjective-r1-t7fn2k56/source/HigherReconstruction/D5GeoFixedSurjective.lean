import HigherReconstruction.D5GeoWeightedAssemble
import HigherReconstruction.D5GeoCoverFiniteSlice

/-! Surjectivity of the original D5 central quotient map into the
actual fixed-pair algebra. This is coefficientwise assembly, not an
inference from dense polynomial image or any complete comparison. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.FixedSurjective
open Chart (Axis Ring3)
open CovariantChart (CoverSeries fixedPair rotation reflection onCentral onFixed)
open FiniteWeighted (sourceWeights coverWeights)
open OrbitPolynomial (readPolynomial)
universe u
variable {K : Type u} [Field K] [CharZero K]

local notation "R₀" => Fibre.RingOf (Surface.surf : Ring3 K)
local notation "S₀" => CoverSeries K
local notation "A₀" => MvPolynomial Axis K

private theorem finite_lift (ι : K) (hi : ι^2 = -1) (α β : K)
    (ha : α^2-α+1=0) (hb : β=α⁻¹) (g : fixedPair α β) (n : ℕ) :
    ∃ q : A₀, (∀ d ∈ q.support, Finsupp.weight sourceWeights d=n) ∧
      onCentral ι hi (readPolynomial q) =
        MvPowerSeries.weightedHomogeneousComponent coverWeights n (g : S₀) := by
  have hg : rotation α β (g : S₀)=(g : S₀) ∧ reflection (g : S₀)=(g : S₀) := g.property
  obtain ⟨p,hp,hr,hs,hd⟩ := CoverFiniteSlice.finite_fixed_slice α β (g : S₀) n hg.1 hg.2
  obtain ⟨q,hq,he⟩ := FiniteWeighted.weighted_polynomial_preimage α β ha hb ι hi p n hr hs hd
  exact ⟨q,hq,he.trans hp⟩

/-- For an arbitrary fixed formal series, the original quotient
really has a preimage, not just finite approximating pairs. -/
theorem arbitrary_fixed_readback (ι : K) (hi : ι^2 = -1) (α β : K)
    (ha : α^2-α+1=0) (hb : β=α⁻¹) (g : fixedPair α β) :
    ∃ f : R₀, onCentral ι hi f=(g : S₀) := by
  classical
  have hall := finite_lift ι hi α β ha hb g
  choose q hq hread using hall
  refine ⟨WeightedAssemble.assembleClass q,?_⟩
  apply MvPowerSeries.ext
  intro d
  have he := (WeightedAssemble.cover_slice ι hi q hq (Finsupp.weight coverWeights d)).trans
    (hread (Finsupp.weight coverWeights d))
  simpa only [MvPowerSeries.coeff_weightedHomogeneousComponent,if_pos rfl] using
    congrArg (fun f : S₀ => MvPowerSeries.coeff d f) he

/-- Surjectivity of the previously defined codomain restriction, with
the exact generator witnesses its definition already takes. -/
theorem onFixed_surjective (ι : K) (hi : ι^2 = -1) (α β : K)
    (ha : α^2-α+1=0) (hb : β=α⁻¹)
    (ab : α*β=1) (hα : α^3 = -1) (hβ : β^3 = -1) :
    Function.Surjective (onFixed ι hi α β ab hα hβ) := by
  intro g
  obtain ⟨f,hf⟩ := arbitrary_fixed_readback ι hi α β ha hb g
  refine ⟨f,?_⟩
  apply Subtype.ext
  change onCentral ι hi f=(g : S₀)
  exact hf

#print axioms arbitrary_fixed_readback
#print axioms onFixed_surjective

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.FixedSurjective
end
