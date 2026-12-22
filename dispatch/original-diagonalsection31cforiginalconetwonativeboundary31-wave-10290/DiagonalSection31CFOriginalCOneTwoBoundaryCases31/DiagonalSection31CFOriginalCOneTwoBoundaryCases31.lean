import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoWholeParent31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleInwardPath31
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Disjoint boundary census in the literal original whole factor.
The six open faces are ground-pair, three aerial-only ordered gaps,
and two aerial-ground triples. The only remaining boundary points
are the two endpoint types with disjoint collapsed pairs. This is
explicit parent data on the true all-factor compactification, not a
claim about an atlas on a space defined by its parent coordinates. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoParentGroundSide31 (j : Fin 2) : ℝ := 2*(j.val:ℝ)-1

theorem cf31COneTwoParentGroundSide_sq31 (j : Fin 2) :
    (cf31COneTwoParentGroundSide31 j)^2 = 1 := by
  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
  · norm_num [cf31COneTwoParentGroundSide31]
  · norm_num [cf31COneTwoParentGroundSide31]

def cf31COneTwoParentGroundOffset31 (j : Fin 2) (w : CF31ARRTWEllipsoidProduct31 0 2) : ℝ :=
  cf31COneTwoParentX31 w-cf31COneTwoParentGroundSide31 j*cf31COneTwoParentD31 w/2

def cf31COneTwoParentAerialSite31 (w : CF31ARRTWEllipsoidProduct31 0 2) : ℝ :=
  cf31COneTwoParentX31 w/cf31COneTwoParentD31 w+1/2

theorem cf31COneTwoParentGroundOffset_sites31 (w : CF31ARRTWEllipsoidProduct31 0 2)
    (j : Fin 2) (hD : cf31COneTwoParentD31 w ≠ 0) :
    cf31COneTwoParentGroundOffset31 j w =
      (cf31COneTwoParentAerialSite31 w-(j.val:ℝ))*cf31COneTwoParentD31 w := by
  unfold cf31COneTwoParentGroundOffset31 cf31COneTwoParentAerialSite31 cf31COneTwoParentGroundSide31
  field_simp [hD] <;> ring

theorem cf31COneTwoParentCorner_values31 (w : cf31ARRTWOpenEllipsoidClosure31 0 2)
    (hH : cf31COneTwoParentH31 w.val=0) (hD : cf31COneTwoParentD31 w.val=0) :
    cf31COneTwoParentX31 w.val = -1 ∨ cf31COneTwoParentX31 w.val = 1 := by
  let X := cf31COneTwoParentX31 w.val
  have hM := (cf31COneTwoParent_spherical31 w.val w.property).2.2
  rw [hH,hD] at hM
  change X^2+2*(0:ℝ)^2+0^2/2=1 at hM
  have he : X^2=1 := by
    calc
      X^2 = X^2+2*(0:ℝ)^2+0^2/2 := by ring
      _ = 1 := hM
  have hz : (X+1)*(X-1)=0 := by nlinarith only [he]
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (by change X = -1; linarith only [h])
  · exact Or.inr (by change X = 1; linarith only [h])

theorem cf31COneTwoParentTriple_values31 (w : cf31ARRTWOpenEllipsoidClosure31 0 2)
    (j : Fin 2) (hH : cf31COneTwoParentH31 w.val=0)
    (hδ : cf31COneTwoParentGroundOffset31 j w.val=0) :
    cf31COneTwoParentD31 w.val = cf31COneTwoTripleFaceGroundGap31 ∧
      cf31COneTwoParentX31 w.val =
        cf31COneTwoParentGroundSide31 j*cf31COneTwoTripleFaceGroundGap31/2 := by
  let X := cf31COneTwoParentX31 w.val
  let D := cf31COneTwoParentD31 w.val
  let s := cf31COneTwoParentGroundSide31 j
  let d := cf31COneTwoTripleFaceGroundGap31
  have hs : s^2=1 := cf31COneTwoParentGroundSide_sq31 j
  obtain ⟨_,hD,hM⟩ := cf31COneTwoParent_spherical31 w.val w.property
  change 0 ≤ D at hD
  change X-s*D/2=0 at hδ
  have eX : X=s*D/2 := sub_eq_zero.mp hδ
  have hX : X^2=D^2/4 := by
    calc
      _ = s^2*D^2/4 := by rw [eX]; ring
      _ = D^2/4 := by rw [hs,one_mul]
  rw [hH] at hM
  change X^2+2*(0:ℝ)^2+D^2/2=1 at hM
  rw [hX] at hM
  have hsq : D^2=d^2 := by
    rw [show d^2=(4/3:ℝ) from cf31COneTwoTripleFaceGroundGap_sq31]
    nlinarith only [hM]
  have hD' : D=d := by
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq hD,Real.sqrt_sq cf31COneTwoTripleFaceGroundGap_pos31.le] at h
  exact ⟨hD',eX.trans (congrArg (fun z : ℝ => s*z/2) hD')⟩

/-- The three parent positions \(a\ne0,1\) are exactly the three
aerial-only cases. The theorem retains corner strata explicitly so
that facet integration will not silently count endpoints twice. -/
theorem cf31COneTwoOriginalBoundaryCases31 (w : cf31ARRTWOpenEllipsoidClosure31 0 2)
    (h : cf31COneTwoParentH31 w.val=0 ∨ cf31COneTwoParentD31 w.val=0) :
    let H := cf31COneTwoParentH31 w.val
    let D := cf31COneTwoParentD31 w.val
    let a := cf31COneTwoParentAerialSite31 w.val
    (0 < H ∧ D=0) ∨
    (H=0 ∧ D=0 ∧ (cf31COneTwoParentX31 w.val = -1 ∨ cf31COneTwoParentX31 w.val = 1)) ∨
    (H=0 ∧ 0 < D ∧ (a < 0 ∨ (0<a ∧ a<1) ∨ 1<a)) ∨
    (∃ j : Fin 2, H=0 ∧ 0 < D ∧ cf31COneTwoParentGroundOffset31 j w.val=0) := by
  intro H D a
  have Hn : 0 ≤ H := (cf31COneTwoParent_spherical31 w.val w.property).1
  have Dn : 0 ≤ D := (cf31COneTwoParent_spherical31 w.val w.property).2.1
  change H=0 ∨ D=0 at h
  by_cases eD : D=0
  · by_cases eH : H=0
    · exact Or.inr (Or.inl ⟨eH,eD,cf31COneTwoParentCorner_values31 w eH eD⟩)
    · exact Or.inl ⟨lt_of_le_of_ne Hn (Ne.symm eH),eD⟩
  · have hD : 0 < D := lt_of_le_of_ne Dn (Ne.symm eD)
    have hH : H=0 := h.resolve_right eD
    rcases lt_trichotomy a 0 with hL | hZ | hR
    · exact Or.inr (Or.inr (Or.inl ⟨hH,hD,Or.inl hL⟩))
    · have c : ((0:Fin 2).val:ℝ)=0 := by norm_num
      refine Or.inr (Or.inr (Or.inr ⟨0,hH,hD,?_⟩))
      rw [cf31COneTwoParentGroundOffset_sites31 w.val 0 eD,c]
      change (a-0)*D=0
      rw [hZ,sub_self,zero_mul]
    · rcases lt_trichotomy a 1 with hL | hE | hU
      · exact Or.inr (Or.inr (Or.inl ⟨hH,hD,Or.inr (Or.inl ⟨hR,hL⟩)⟩))
      · have c : ((1:Fin 2).val:ℝ)=1 := by norm_num
        refine Or.inr (Or.inr (Or.inr ⟨1,hH,hD,?_⟩))
        rw [cf31COneTwoParentGroundOffset_sites31 w.val 1 eD,c]
        change (a-1)*D=0
        rw [hE,sub_self,zero_mul]
      · exact Or.inr (Or.inr (Or.inl ⟨hH,hD,Or.inr (Or.inr hU)⟩))

#print axioms cf31COneTwoParentGroundOffset_sites31
#print axioms cf31COneTwoParentCorner_values31
#print axioms cf31COneTwoParentTriple_values31
#print axioms cf31COneTwoOriginalBoundaryCases31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
