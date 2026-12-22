import HigherReconstruction.DiagonalSection31CFOriginalA8GivenCornerChartShrink31
import HigherReconstruction.DiagonalSection31CFOriginalA8LabelledForgetPhaseGerm31

/-! Shrinking a given published corner chart leaves its chart coordinates
and original open orbit map unchanged. The orbit of a point in the
shrunken strict sector is reconstructed from the original interior
incidence; no precompact interior cover or integral is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

abbrev cf31A8CornerChartRange31
    (C : Finset (Slot b n)) (W : Set (cf31A8CornerSector C)) : Set (Chart ℝ b n) :=
  (Subtype.val : cf31A8CornerSector C → Chart ℝ b n) '' W

structure CF31OriginalA8CornerLabelPatch
    {X : Type*} [TopologicalSpace X] (j : cf31OriginalOpenOrbit b n → X)
    (V : Set X) (C : Finset (Slot b n)) (W : Set (cf31A8CornerSector C))
    (c : V ≃ₜ W) (f : Chart ℝ b n → Chart ℝ b n) where
  neighborhood : Set X
  domain : Set (Chart ℝ b n)
  closurePatch : Set (Chart ℝ b n)
  orbit : domain → cf31OriginalOpenOrbit b n
  neighborhood_open : IsOpen neighborhood
  neighborhood_subset : neighborhood ⊆ V
  domain_open : IsOpen domain
  closure_compact : IsCompact closurePatch
  domain_subset : domain ⊆ closurePatch
  closure_subset : closurePatch ⊆ cf31A8CornerChartRange31 C W
  domain_strict : domain ⊆ cf31A8CornerStrict C
  orbit_mem (y : domain) : j (orbit y) ∈ neighborhood
  coord (y : domain) :
    ((cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)) (orbit y)).val = f y.val
  chart (y : domain) :
    ((c ⟨j (orbit y), neighborhood_subset (orbit_mem y)⟩).val).val = y.val
  incidence (x : OpenChart ℝ b n) :
    j ((cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)).symm x) ∈ neighborhood ↔
      x.val ∈ f '' domain
  injOn : Set.InjOn f domain
  target : f '' domain ⊆ actualRealChartDomain31 b n

theorem cf31OriginalA8_shrinkCornerLabelPatch31
    {X : Type*} [TopologicalSpace X] (j : cf31OriginalOpenOrbit b n → X)
    (V : Set X) (C : Finset (Slot b n)) (W : Set (cf31A8CornerSector C))
    (c : V ≃ₜ W) (f : Chart ℝ b n → Chart ℝ b n) (x : V)
    (hV : IsOpen V) (hW : IsOpen W)
    (hinterior : ∀ z : V, ((c z).val).val ∈ cf31A8CornerStrict C ↔ z.val ∈ Set.range j)
    (hcoord : ∀ (q : cf31OriginalOpenOrbit b n) (hq : j q ∈ V),
      f ((c ⟨j q, hq⟩).val).val =
        ((cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)) q).val) :
    ∃ p : CF31OriginalA8CornerLabelPatch j V C W c f, x.val ∈ p.neighborhood := by
  let χ := cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)
  obtain ⟨V', U, K, hV', hxV', hVV, hU, hK, hUK, hKW, hinc⟩ :=
    cf31OriginalA8_shrinkGivenCornerChart31 V hV C W hW c x
  have hpre (y : U) : ∃ (q : cf31OriginalOpenOrbit b n) (hq : j q ∈ V),
      j q ∈ V' ∧ ((c ⟨j q, hq⟩).val).val = y.val := by
    obtain ⟨w, hw, ew⟩ := hKW (hUK y.property)
    let t : W := ⟨w, hw⟩
    let z : V := c.symm t
    have e : ((c z).val).val = y.val :=
      (congrArg (fun v : W => v.val.val) (c.apply_symm_apply t)).trans ew
    have he : ((c z).val).val ∈ U := e.symm ▸ y.property
    obtain ⟨hz, hs⟩ := (hinc z).1 he
    obtain ⟨q, eq⟩ := (hinterior z).1 hs
    have hq : j q ∈ V' := eq.symm ▸ hz
    have ez : (⟨j q, hVV hq⟩ : V) = z := Subtype.ext eq
    exact ⟨q, hVV hq, hq, (congrArg (fun v : V => (c v).val.val) ez).trans e⟩
  let o : U → cf31OriginalOpenOrbit b n := fun y => Classical.choose (hpre y)
  have ho (y : U) : ∃ (hq : j (o y) ∈ V),
      j (o y) ∈ V' ∧ ((c ⟨j (o y), hq⟩).val).val = y.val :=
    Classical.choose_spec (hpre y)
  have hmem (y : U) : j (o y) ∈ V' := by
    obtain ⟨_, hm, _⟩ := ho y
    exact hm
  have hchart (y : U) : (c ⟨j (o y), hVV (hmem y)⟩).val.val = y.val := by
    obtain ⟨_, _, hc⟩ := ho y
    exact hc
  have hread (y : U) : (χ (o y)).val = f y.val :=
    (hcoord (o y) (hVV (hmem y))).symm.trans (congrArg f (hchart y))
  have hstrict : U ⊆ cf31A8CornerStrict C := by
    intro y hy
    let t : U := ⟨y, hy⟩
    have h := (hinterior ⟨j (o t), hVV (hmem t)⟩).2 ⟨o t, rfl⟩
    have e : ((c ⟨j (o t), hVV (hmem t)⟩).val).val = y := hchart t
    rw [← e]
    exact h
  have hinj : Set.InjOn f U := by
    intro y hy z hz eq
    let y' : U := ⟨y, hy⟩
    let z' : U := ⟨z, hz⟩
    have e : o y' = o z' :=
      χ.injective (Subtype.ext ((hread y').trans (eq.trans (hread z').symm)))
    have es : (⟨j (o y'), hVV (hmem y')⟩ : V) = ⟨j (o z'), hVV (hmem z')⟩ :=
      Subtype.ext (congrArg j e)
    exact (hchart y').symm.trans
      ((congrArg (fun v : V => (c v).val.val) es).trans (hchart z'))
  have hinc' (a : OpenChart ℝ b n) : j (χ.symm a) ∈ V' ↔ a.val ∈ f '' U := by
    constructor
    · intro ha
      let q := χ.symm a
      let z : V := ⟨j q, hVV ha⟩
      have hz : (c z).val.val ∈ U :=
        (hinc z).2 ⟨ha, (hinterior z).2 ⟨q, rfl⟩⟩
      have eq : f (c z).val.val = a.val :=
        (hcoord q z.property).trans (congrArg Subtype.val (χ.apply_symm_apply a))
      exact ⟨(c z).val.val, hz, eq⟩
    · rintro ⟨y, hy, eq⟩
      let y' : U := ⟨y, hy⟩
      have e : χ (o y') = a := Subtype.ext ((hread y').trans eq)
      have eo : o y' = χ.symm a := χ.injective (e.trans (χ.apply_symm_apply a).symm)
      rw [← eo]
      exact hmem y'
  have htarget : f '' U ⊆ actualRealChartDomain31 b n := by
    rintro a ⟨y, hy, eq⟩
    let z := χ (o ⟨y, hy⟩)
    have hz : z.val ∈ actualRealChartDomain31 b n :=
      ⟨z.property.1, z.property.2.1, z.property.2.2⟩
    exact ((hread ⟨y, hy⟩).trans eq) ▸ hz
  exact ⟨⟨V', U, K, o, hV', hVV, hU, hK, hUK, hKW, hstrict, hmem,
    hread, hchart, hinc', hinj, htarget⟩, hxV'⟩

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_shrinkCornerLabelPatch31
