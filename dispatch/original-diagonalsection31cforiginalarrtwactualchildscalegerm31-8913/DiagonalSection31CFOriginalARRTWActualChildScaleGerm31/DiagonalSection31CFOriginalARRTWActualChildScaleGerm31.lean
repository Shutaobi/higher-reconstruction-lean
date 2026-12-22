import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildScaleRead31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidLeafSeparation31

/-! In a fixed canonical collision chart the actual radius read
extends smoothly in the surrounding labelled coordinates, including
at radius zero. The two selected child labels come from the
intrinsic moment-one factor; they do not have to separate in the
parent. Only a nonzero child coordinate component is inverted. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cf31ARRTWActualChildScale_ambientGerm31 {k : WithTop ℕ∞}
    (B S : CF31ARRTWRetainedSubset31 b n) (hSB : S.val ⊆ B.val)
    (P : ↥B.val → E → ℝ × ℝ) (Q : ↥S.val → E → ℝ × ℝ)
    (N : Set E) (hN : IsOpen N) (y₀ : E) (hyN : y₀ ∈ N)
    (hP : ∀ i, ContDiffOn ℝ k (P i) N) (hQ : ∀ i, ContDiffOn ℝ k (Q i) N)
    (A : Set E) (w : E → CF31ARRTWEllipsoidProduct31 b n)
    (hyA : y₀ ∈ A)
    (hw : ∀ y ∈ A, w y ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (readP : ∀ y ∈ A, ∀ i, P i y = (w y B).val i)
    (readQ : ∀ y ∈ A, ∀ i, Q i y = (w y S).val i) :
    ∃ (O : Set E) (R : E → ℝ), IsOpen O ∧ y₀ ∈ O ∧ O ⊆ N ∧
      ContDiffOn ℝ k R O ∧ ∀ y ∈ O ∩ A, R y = cf31ARRTWActualChildScale31 B S hSB (w y) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one S.property)
  let I : ↥S.val := ⟨i,hi⟩
  obtain ⟨J,hJ⟩ := cf31ARRTWEllipsoid_leafSeparation31 (w y₀ S) I
  let iB : ↥B.val := ⟨I.val,hSB I.property⟩
  let jB : ↥B.val := ⟨J.val,hSB J.property⟩
  let p (y : E) := P jB y-P iB y
  let q (y : E) := Q J y-Q I y
  have hp : ContDiffOn ℝ k p N := (hP jB).sub (hP iB)
  have hq : ContDiffOn ℝ k q N := (hQ J).sub (hQ I)
  have qRead (y : E) (hy : y ∈ A) : q y = (w y S).val J - (w y S).val I :=
    congrArg₂ (fun a d : ℝ × ℝ => a-d) (readQ y hy J) (readQ y hy I)
  have pRead (y : E) (hy : y ∈ A) :
      p y = cf31ARRTWActualChildInParent31 B S hSB (w y) J -
        cf31ARRTWActualChildInParent31 B S hSB (w y) I :=
    congrArg₂ (fun a d : ℝ × ℝ => a-d) (readP y hy jB) (readP y hy iB)
  have hnz : q y₀ ≠ 0 := fun h => hJ (sub_eq_zero.mp ((qRead y₀ hyA).symm.trans h))
  have pick (a : (ℝ × ℝ) →L[ℝ] ℝ) (h₀ : a (q y₀) ≠ 0) :
      ∃ (O : Set E) (R : E → ℝ), IsOpen O ∧ y₀ ∈ O ∧ O ⊆ N ∧
        ContDiffOn ℝ k R O ∧ ∀ y ∈ O ∩ A, R y = cf31ARRTWActualChildScale31 B S hSB (w y) := by
    let O : Set E := N ∩ (fun y => a (q y)) ⁻¹' ({0} : Set ℝ)ᶜ
    have hQ' : ContDiffOn ℝ k (fun y => a (q y)) N := a.contDiff.comp_contDiffOn hq
    have hP' : ContDiffOn ℝ k (fun y => a (p y)) N := a.contDiff.comp_contDiffOn hp
    have hO : IsOpen O := hQ'.continuousOn.isOpen_inter_preimage hN isClosed_singleton.isOpen_compl
    have hn (y : E) (hy : y ∈ O) : a (q y) ≠ 0 := hy.2
    refine ⟨O,fun y => a (p y) / a (q y),hO,⟨hyN,h₀⟩,Set.inter_subset_left,
      (hP'.mono Set.inter_subset_left).fun_div (hQ'.mono Set.inter_subset_left) hn,?_⟩
    intro y hy
    have e : p y = cf31ARRTWActualChildScale31 B S hSB (w y) • q y :=
      (pRead y hy.2).trans ((cf31ARRTWActualChildGap_onClosure31 B S hSB J I (w y) (hw y hy.2)).trans
        (congrArg (fun z : ℝ × ℝ => cf31ARRTWActualChildScale31 B S hSB (w y) • z)
          (qRead y hy.2).symm))
    have h : a (p y) = cf31ARRTWActualChildScale31 B S hSB (w y) * a (q y) := by
      simpa only [map_smul,smul_eq_mul] using congrArg (fun z : ℝ × ℝ => a z) e
    exact (div_eq_iff (hn y hy.1)).mpr h
  by_cases h : (q y₀).1 = 0
  · have h' : (q y₀).2 ≠ 0 := fun e => hnz (Prod.ext h e)
    exact pick (ContinuousLinearMap.snd ℝ ℝ ℝ) h'
  · exact pick (ContinuousLinearMap.fst ℝ ℝ ℝ) h

#print axioms cf31ARRTWActualChildScale_ambientGerm31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
