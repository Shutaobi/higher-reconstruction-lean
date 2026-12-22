import HigherReconstruction.D5GeoJetDensity
/-! Lift an arbitrary isomorphism of ordinary finite quotients of
embedding dimension four. The two systems of lifted coordinates have
mutually inverse tangent maps, with no choice made by the isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Jets22
open V QuotientLift QuotientTangent QuotientContact
open MvPowerSeries (X C constantCoeff)
open Singular (polys subAt ordinary)
universe u
variable {K : Type u} [Field K]
local notation "m" => ordinary K
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {I J : Ideal (S K)}

def augment (small : I ≤ m^2) : RingAt I →+* K :=
  Ideal.Quotient.lift I constantCoeff (fun _ h => const_of_m2 (small h))

@[simp] theorem augment_cut (small : I ≤ m^2) (f : S K) :
    augment small (cut I f) = constantCoeff f := Ideal.Quotient.lift_mk _ _ _

theorem unit_lift (small : I ≤ m^2) {f : S K} (hu : IsUnit (cut I f)) : IsUnit f := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  rw [← augment_cut small]
  exact hu.map _

theorem lift (small : I ≤ m^2)
    (n : ℕ) (hi : m^n ≤ I) (hj : m^n ≤ J) (e : RingAt I ≃ₐ[K] RingAt J) :
    ∃ (a : V → S K) (ha : ∀ j, constantCoeff (a j) = 0),
       ∀ f, cut J (subAt a ha f) = e (cut I f) := by
  choose a al using fun j : V => cut_onto J (e (cut I (X j)))
  have ha (j : V) : constantCoeff (a j) = 0 := by
    by_contra hn
    have hunit := MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)
    have h := hunit.map (cut J)
    rw [al j] at h
    have hq := h.map e.symm.toAlgHom
    rw [AlgEquiv.coe_algHom,AlgEquiv.symm_apply_apply] at hq
    have cz := (MvPowerSeries.isUnit_iff_constantCoeff.mp (unit_lift small hq)).ne_zero
    exact cz (MvPowerSeries.constantCoeff_X _)
  refine ⟨a,ha,equal_of_coordinates ((cut J).comp (subAt a ha)) (e.toAlgHom.comp (cut I))
    ?_ n ?_ ?_⟩
  · intro j
    change cut J (subAt a ha (X j)) = e (cut I (X j))
    rw [Singular.subAt_X,al]
  · intro f hf
    exact cut_zero.mpr (hj (OrdinaryProjection.subAt_preserves a ha n hf))
  · intro f hf
    change e (cut I f) = 0
    rw [cut_zero.mpr (hi hf),map_zero]

/-- No formal lift of the inverse is presumed: the inverse here is only
on the tangent space of the four-variable ambient ring. -/
theorem tangent (small : I ≤ m^2) (small' : J ≤ m^2)
    (n : ℕ) (hi : m^n ≤ I) (hj : m^n ≤ J) (e : RingAt I ≃ₐ[K] RingAt J) :
    ∃ (a b : V → S K) (ha : ∀ j, constantCoeff (a j) = 0) (hb : ∀ j, constantCoeff (b j) = 0),
      (∀ f, cut J (subAt a ha f) = e (cut I f)) ∧
      (∀ j, subAt b hb (subAt a ha (X j)) - X j ∈ m^2) ∧
      (∀ j, subAt a ha (subAt b hb (X j)) - X j ∈ m^2) := by
  obtain ⟨a,ha,ea⟩ := lift small n hi hj e
  obtain ⟨b,hb,eb⟩ := lift small' n hj hi e.symm
  refine ⟨a,b,ha,hb,ea,?_,?_⟩
  · intro j
    apply small
    rw [← cut_zero,map_sub,eb,ea,AlgEquiv.symm_apply_apply,sub_self]
  · intro j
    apply small'
    rw [← cut_zero,map_sub,ea,eb,AlgEquiv.apply_symm_apply,sub_self]

end Jets22
end HigherReconstruction.D5Contact.Formal.Geometry
