import HigherReconstruction.DiagonalSection31CFOriginalARRTWOriginalChildCenterIn31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWNativeChildMomentConstraints31

/-! Actual maximal children in the weighted ARRTW gauge. Each
child uses the very same native parent coordinates. The branch
for a singleton has no radial coordinate and is not padded with
a dummy retained ellipsoid. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWActualParentLeaf31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (B : CF31ARRTWRetainedSubset31 b n) (i : CFDoubleLabels31 b n) : ℝ × ℝ := by
  classical
  exact if h : i ∈ B.val then (w B).val ⟨i,h⟩ else 0

theorem cf31ARRTWActualParentLeaf_mem31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (B : CF31ARRTWRetainedSubset31 b n) (i : CFDoubleLabels31 b n) (hi : i ∈ B.val) :
    cf31ARRTWActualParentLeaf31 w B i = (w B).val ⟨i,hi⟩ := by
  classical
  unfold cf31ARRTWActualParentLeaf31
  exact dif_pos hi

theorem cf31ARRTWActualParentLeaf_sum31 {M : Type*} [AddCommMonoid M]
    (w : CF31ARRTWEllipsoidProduct31 b n) (B : CF31ARRTWRetainedSubset31 b n)
    (S : Finset (CFDoubleLabels31 b n)) (hSB : S ⊆ B.val) (f : ℝ × ℝ → M) :
    (∑ i : ↥S, f ((w B).val ⟨i.val,hSB i.property⟩)) =
      ∑ i ∈ S, f (cf31ARRTWActualParentLeaf31 w B i) := by
  calc
    _ = ∑ i : ↥S, f (cf31ARRTWActualParentLeaf31 w B i.val) :=
      Finset.sum_congr rfl (fun i _ =>
        congrArg f (cf31ARRTWActualParentLeaf_mem31 w B i.val (hSB i.property)).symm)
    _ = _ := Finset.sum_attach S (fun i => f (cf31ARRTWActualParentLeaf31 w B i))

def cf31ARRTWActualChildRadiusAll31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (B : CF31ARRTWRetainedSubset31 b n) (S : Finset (CFDoubleLabels31 b n))
    (hSB : S ⊆ B.val) : ℝ :=
  if h : 1 < S.card then cf31ARRTWActualChildScale31 B ⟨S,h⟩ hSB w else 0

private theorem cf31ARRTWActualChildCenter_singleton31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (B : CF31ARRTWRetainedSubset31 b n) (j : CFDoubleLabels31 b n)
    (h : ({j} : Finset (CFDoubleLabels31 b n)) ⊆ B.val) :
    cf31ARRTWChildCenterIn31 B {j} h w = cf31ARRTWActualParentLeaf31 w B j := by
  classical
  let S : Finset (CFDoubleLabels31 b n) := {j}
  apply Prod.ext
  · change ((∑ i : ↥S, ((w B).val ⟨i.val,h i.property⟩).1) /
        ((Finset.univ : Finset (↥S)).card : ℝ)) = _
    rw [cf31ARRTWActualParentLeaf_sum31 w B S h Prod.fst,Finset.card_univ,Fintype.card_coe]
    simp [S]
  · change ((∑ i : ↥S, ((w B).val ⟨i.val,h i.property⟩).2) /
        ((Finset.univ : Finset (↥S)).card : ℝ)) = _
    rw [cf31ARRTWActualParentLeaf_sum31 w B S h Prod.snd,Finset.card_univ,Fintype.card_coe]
    simp [S]

theorem cf31ARRTWActualChildMoments_finset31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n) (B : CF31ARRTWRetainedSubset31 b n)
    (S : Finset (CFDoubleLabels31 b n)) (hSB : S ⊆ B.val) :
    let p := cf31ARRTWActualParentLeaf31 w B
    let a := cf31ARRTWChildCenterIn31 B S hSB w
    let r := cf31ARRTWActualChildRadiusAll31 w B S hSB
    (∑ i ∈ S, (p i).1) = (S.card : ℝ) * a.1 ∧
    (∑ i ∈ S, (p i).2) = (S.card : ℝ) * a.2 ∧
    (∑ i ∈ S, ((p i).1 ^ 2 + (p i).2 ^ 2)) = (S.card : ℝ) * (a.1 ^ 2 + a.2 ^ 2) + r ^ 2 := by
  classical
  intro p a r
  by_cases h : 1 < S.card
  · let T : CF31ARRTWRetainedSubset31 b n := ⟨S,h⟩
    have er : r = cf31ARRTWActualChildScale31 B T hSB w := dif_pos h
    have e := cf31ARRTWNativeChildParent_moments31 w hw B T hSB
    rw [er]
    exact ⟨(cf31ARRTWActualParentLeaf_sum31 w B S hSB Prod.fst).symm.trans e.1,
      (cf31ARRTWActualParentLeaf_sum31 w B S hSB Prod.snd).symm.trans e.2.1,
      (cf31ARRTWActualParentLeaf_sum31 w B S hSB (fun z => z.1 ^ 2 + z.2 ^ 2)).symm.trans e.2.2⟩
  · by_cases ne : S.Nonempty
    · have hc : S.card = 1 := by have := Finset.card_pos.mpr ne; omega
      obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hc
      subst S
      have ea : a = p j := cf31ARRTWActualChildCenter_singleton31 w B j hSB
      have er : r = 0 := dif_neg h
      rw [ea,er]
      simp
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp ne
      subst S
      have er : r = 0 := dif_neg h
      rw [er]
      simp

#print axioms cf31ARRTWActualParentLeaf_mem31
#print axioms cf31ARRTWActualParentLeaf_sum31
#print axioms cf31ARRTWActualChildMoments_finset31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
