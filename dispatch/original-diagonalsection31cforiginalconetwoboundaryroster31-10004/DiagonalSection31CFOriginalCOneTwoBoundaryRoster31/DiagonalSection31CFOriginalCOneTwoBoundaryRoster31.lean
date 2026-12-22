import HigherReconstruction.HRMarkedCFOriginalCompactBoundaryLabels31

/-! The full six-face roster of the original ordered one-aerial/two-ground
chamber. These are the existing compact boundary labels, retaining all
three empty-ground gap indices. This is a label equivalence, not a claim
that the compactification or Stokes integration has been installed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace

inductive CF31OriginalCOneTwoFace where
  | groundPair
  | aerialGap (i : Fin 3)
  | aerialGround (j : Fin 2)

private theorem cf31OriginalCOneTwoLabel_aerialCard31 (p : CFKontsevichOrderedS2Label31 0 2) :
    p.aerials.card ≤ 1 := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (p.aerials.card_le_univ : p.aerials.card ≤ Fintype.card (Fin (0+1)))

private theorem cf31OriginalCOneTwoLabel_groundOnly31 (p : CFKontsevichOrderedS2Label31 0 2)
    (h : p.aerials.card = 0) : p.length = 2 ∧ p.before = 0 := by
  have h₁ := p.inside_stable
  have h₂ := p.block_bound
  omega

private theorem cf31OriginalCOneTwoLabel_aerialCase31 (p : CFKontsevichOrderedS2Label31 0 2)
    (h : p.aerials.card ≠ 0) :
    p.aerials = Finset.univ ∧ p.aerials.card = 1 ∧ p.length ≤ 1 := by
  have hc := cf31OriginalCOneTwoLabel_aerialCard31 p
  have h₁ : p.aerials.card = 1 := by omega
  have hf : (Finset.univ : Finset (Fin (0+1))).card ≤ p.aerials.card := by
    rw [Finset.card_univ, Fintype.card_fin, h₁]
    exact Nat.le_refl 1
  have hu : p.aerials = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hf
  have hp := p.proper
  exact ⟨hu,h₁,by omega⟩

def cf31OriginalCOneTwoFace_label31 :
    CF31OriginalCOneTwoFace → CFKontsevichOrderedS2Label31 0 2
  | .groundPair =>
    { aerials := ∅, before := 0, length := 2
      block_bound := by decide
      inside_stable := by decide
      proper := by decide }
  | .aerialGap i =>
    { aerials := Finset.univ, before := i.val, length := 0
      block_bound := Nat.le_of_lt_succ i.isLt
      inside_stable := by decide
      proper := by decide }
  | .aerialGround j =>
    { aerials := Finset.univ, before := j.val, length := 1
      block_bound := j.isLt
      inside_stable := by decide
      proper := by decide }

def cf31OriginalCOneTwoFace_ofLabel31 (p : CFKontsevichOrderedS2Label31 0 2) :
    CF31OriginalCOneTwoFace :=
  if h : p.aerials.card = 0 then .groundPair
  else if hL : p.length = 0 then
    .aerialGap ⟨p.before, by have hb := p.block_bound; omega⟩
  else .aerialGround ⟨p.before, by
    have hb := p.block_bound
    have hLen := (cf31OriginalCOneTwoLabel_aerialCase31 p h).2.2
    omega⟩

private theorem cf31OriginalCOneTwoFace_ofLabel_label31 (f : CF31OriginalCOneTwoFace) :
    cf31OriginalCOneTwoFace_ofLabel31 (cf31OriginalCOneTwoFace_label31 f) = f := by
  cases f with
  | groundPair => rfl
  | aerialGap i =>
    have h : (Finset.univ : Finset (Fin (0+1))).card ≠ 0 := by decide
    simp only [cf31OriginalCOneTwoFace_label31, cf31OriginalCOneTwoFace_ofLabel31,
      dif_neg h, dif_pos rfl]
  | aerialGround j =>
    have h : (Finset.univ : Finset (Fin (0+1))).card ≠ 0 := by decide
    have h₁ : (1:ℕ) ≠ 0 := by decide
    simp only [cf31OriginalCOneTwoFace_label31, cf31OriginalCOneTwoFace_ofLabel31,
      dif_neg h, dif_neg h₁]

private theorem cf31OriginalCOneTwoFace_label_ofLabel31 (p : CFKontsevichOrderedS2Label31 0 2) :
    cf31OriginalCOneTwoFace_label31 (cf31OriginalCOneTwoFace_ofLabel31 p) = p := by
  unfold cf31OriginalCOneTwoFace_ofLabel31
  by_cases h : p.aerials.card = 0
  · rw [dif_pos h]
    obtain ⟨hL,hN⟩ := cf31OriginalCOneTwoLabel_groundOnly31 p h
    exact cfKontsevichS2Label_ext31 (Finset.card_eq_zero.mp h).symm hN.symm hL.symm
  · rw [dif_neg h]
    obtain ⟨hu,_,hle⟩ := cf31OriginalCOneTwoLabel_aerialCase31 p h
    by_cases hL : p.length = 0
    · rw [dif_pos hL]
      exact cfKontsevichS2Label_ext31 hu.symm rfl hL.symm
    · rw [dif_neg hL]
      have hL' : p.length = 1 := by omega
      exact cfKontsevichS2Label_ext31 hu.symm rfl hL'.symm

def cf31OriginalCOneTwoFace_equiv31 :
    CF31OriginalCOneTwoFace ≃ CFKontsevichOrderedS2Label31 0 2 where
  toFun := cf31OriginalCOneTwoFace_label31
  invFun := cf31OriginalCOneTwoFace_ofLabel31
  left_inv := cf31OriginalCOneTwoFace_ofLabel_label31
  right_inv := cf31OriginalCOneTwoFace_label_ofLabel31

theorem cf31OriginalCOneTwo_noS131 (p : CFOriginalOrderedS1Label31 0) : False := by
  have h : p.val.card ≤ 1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (p.val.card_le_univ : p.val.card ≤ Fintype.card (Fin (0+1)))
  have hp := p.property
  omega

def cf31OriginalCOneTwoBoundary_equiv31 :
    CF31OriginalCOneTwoFace ≃ CFOriginalCompactBoundaryLabels31 0 2 where
  toFun f := .inl (cf31OriginalCOneTwoFace_equiv31 f)
  invFun p := match p with
    | .inl q => cf31OriginalCOneTwoFace_equiv31.symm q
    | .inr q => (cf31OriginalCOneTwo_noS131 q).elim
  left_inv f := cf31OriginalCOneTwoFace_equiv31.symm_apply_apply f
  right_inv p := by
    cases p with
    | inl q => exact congrArg Sum.inl (cf31OriginalCOneTwoFace_equiv31.apply_symm_apply q)
    | inr q => exact (cf31OriginalCOneTwo_noS131 q).elim

#print axioms cf31OriginalCOneTwoFace_equiv31
#print axioms cf31OriginalCOneTwoBoundary_equiv31

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
end
