import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoRetainedRoster31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildScaleRead31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedChildClosureRead31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWPairPointRead31

/-! On the literal ARRTW closure of the ordered one-aerial/two-ground
chamber the whole factor and precisely the two retained triples
detect all labelled factors. This is a single global comparison of
compact carriers, not an inference of a corner atlas or Stokes. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

private theorem cf31COneTwoFixedDirection_factorEq31
    (p : CFDoubleOpenPair31 0 2)
    (x y : CF31ARRTWEllipsoid (↥(cf31ARRTWPairSubset31 p).val))
    (h : cf31ARRTWPairDirection31 p x = cf31ARRTWPairDirection31 p y) : x = y := by
  have first := ((cf31ARRTWPairPointOfDirection_read31 p x false).symm.trans
    (congrArg (cf31ARRTWPairPointOfDirection31 false) h)).trans
    (cf31ARRTWPairPointOfDirection_read31 p y false)
  have second := ((cf31ARRTWPairPointOfDirection_read31 p x true).symm.trans
    (congrArg (cf31ARRTWPairPointOfDirection31 true) h)).trans
    (cf31ARRTWPairPointOfDirection_read31 p y true)
  apply Subtype.ext
  funext i
  have hi : i.val ∈ ({p.val.1,p.val.2} : Finset (CFDoubleLabels31 0 2)) := i.property
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with h₀ | h₁
  · have he : i = cf31ARRTWPairFirst31 p := Subtype.ext h₀
    exact (congrArg x.val he).trans (first.trans (congrArg y.val he).symm)
  · have he : i = cf31ARRTWPairSecond31 p := Subtype.ext h₁
    exact (congrArg x.val he).trans (second.trans (congrArg y.val he).symm)

private theorem cf31COneTwoScale_posOfSeparation31
    (w : CF31ARRTWEllipsoidProduct31 0 2) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2)
    (B S : CF31ARRTWRetainedSubset31 0 2) (hSB : S.val ⊆ B.val) (i j : ↥S.val)
    (h : cf31ARRTWActualChildInParent31 B S hSB w i ≠ cf31ARRTWActualChildInParent31 B S hSB w j) :
    0 < cf31ARRTWActualChildScale31 B S hSB w := by
  have hnon : 0 ≤ cf31ARRTWActualChildScale31 B S hSB w := Real.sqrt_nonneg _
  apply lt_of_le_of_ne hnon
  intro e
  have hgap := cf31ARRTWActualChildGap_onClosure31 B S hSB i j w hw
  rw [← e,zero_smul] at hgap
  exact h (sub_eq_zero.mp hgap)

private theorem cf31COneTwoRetained_sameParent31
    (w v : CF31ARRTWEllipsoidProduct31 0 2)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2) (hv : v ∈ cf31ARRTWOpenEllipsoidClosure31 0 2)
    (B S : CF31ARRTWRetainedSubset31 0 2) (hSB : S.val ⊆ B.val)
    (hB : w B = v B)
    (h : ∃ i j : ↥S.val, cf31ARRTWActualChildInParent31 B S hSB w i ≠
      cf31ARRTWActualChildInParent31 B S hSB w j) : w S = v S := by
  obtain ⟨i,j,hij⟩ := h
  let p (z : CF31ARRTWEllipsoidProduct31 0 2) := cf31ARRTWActualChildInParent31 B S hSB z
  have ep : p w = p v := by
    funext a
    exact congrArg (fun z : CF31ARRTWEllipsoid (↥B.val) => z.val ⟨a.val,hSB a.property⟩) hB
  have hvij : p v i ≠ p v j := by
    change p w i ≠ p w j at hij
    rw [← ep]
    exact hij
  have hwp := cf31COneTwoScale_posOfSeparation31 w hw B S hSB i j hij
  have hvp := cf31COneTwoScale_posOfSeparation31 v hv B S hSB i j hvij
  apply Subtype.ext
  funext a
  calc
    _ = cf31ARRTWClusterShape31 Finset.univ (p w) a :=
      (cf31ARRTWRetainedChild_onClosure31 B S hSB a w hw hwp).symm
    _ = cf31ARRTWClusterShape31 Finset.univ (p v) a :=
      congrArg (fun x => cf31ARRTWClusterShape31 Finset.univ x a) ep
    _ = _ := cf31ARRTWRetainedChild_onClosure31 B S hSB a v hv hvp

abbrev CF31COneTwoThreeCoordinates31 :=
  CF31ARRTWEllipsoid (↥(cf31ARRTWWholeRetained31 0 2).val) ×
    ((j : Fin 2) → CF31ARRTWEllipsoid (↥(cf31COneTwoTriple31 j).val))

def cf31COneTwoThreeFactor31 (w : CF31ARRTWEllipsoidProduct31 0 2) :
    CF31COneTwoThreeCoordinates31 :=
  (w (cf31ARRTWWholeRetained31 0 2), fun j => w (cf31COneTwoTriple31 j))

theorem cf31COneTwoThreeFactor_continuous31 :
    Continuous cf31COneTwoThreeFactor31 :=
  (continuous_apply (cf31ARRTWWholeRetained31 0 2)).prodMk
    (continuous_pi (fun j => continuous_apply (cf31COneTwoTriple31 j)))

theorem cf31COneTwoThreeFactor_injOn31 :
    Set.InjOn cf31COneTwoThreeFactor31 (cf31ARRTWOpenEllipsoidClosure31 0 2) := by
  intro w hw v hv he
  let B := cf31ARRTWWholeRetained31 0 2
  have hB : w B = v B := congrArg Prod.fst he
  have hT (j : Fin 2) : w (cf31COneTwoTriple31 j) = v (cf31COneTwoTriple31 j) :=
    congrArg (fun z : CF31COneTwoThreeCoordinates31 => z.2 j) he
  have hP := cf31COneTwoParentAt_chamber31 w hw
  have hSphere := (cf31COneTwoParent_spherical31 w hw).2.2
  let u := cf31COneTwoParentAt31 w cf31COneTwoUpper31
  let g (j : Fin 2) := cf31COneTwoParentAt31 w (cf31COneTwoGround31 j)
  funext S
  rcases cf31COneTwoRetainedRoster31 S.val S.property with hS | hp | hq | htr | hboth
  · have e : S = B := Subtype.ext hS
    rw [e]
    exact hB
  · have e : S = cf31ARRTWPairSubset31 cf31COneTwoVerticalPair31 := Subtype.ext hp
    rw [e]
    exact cf31COneTwoFixedDirection_factorEq31 _ _ _
      ((cf31COneTwoVerticalDirection31 w hw).trans (cf31COneTwoVerticalDirection31 v hv).symm)
  · have e : S = cf31ARRTWPairSubset31 cf31COneTwoGroundPair31 := Subtype.ext hq
    rw [e]
    exact cf31COneTwoFixedDirection_factorEq31 _ _ _
      ((cf31COneTwoGroundDirection31 w hw).trans (cf31COneTwoGroundDirection31 v hv).symm)
  · obtain ⟨j,hSB,hg,ha⟩ := htr
    let T := cf31COneTwoTriple31 j
    have hsep := cf31COneTwoTriple_crossSeparation31 j w hw
    apply cf31COneTwoRetained_sameParent31 w v hw hv T S hSB (hT j)
    rcases ha with hu | hℓ
    · refine ⟨⟨cf31COneTwoUpper31,hu⟩,⟨cf31COneTwoGround31 j,hg⟩,?_⟩
      exact hsep.1
    · refine ⟨⟨cf31COneTwoLower31,hℓ⟩,⟨cf31COneTwoGround31 j,hg⟩,?_⟩
      exact hsep.2
  · obtain ⟨hg₀,hg₁,ha⟩ := hboth
    let hSB : S.val ⊆ B.val := Finset.subset_univ _
    apply cf31COneTwoRetained_sameParent31 w v hw hv B S hSB hB
    by_cases e : g 0 = g 1
    · have hap : u ≠ g 0 := by
        intro eq
        have ea : u.1 = (g 0).1 := congrArg Prod.fst eq
        have eb : u.2 = (g 0).2 := congrArg Prod.snd eq
        have ec : (g 0).1 = (g 1).1 := congrArg Prod.fst e
        have ez : (g 0).2 = 0 := hP.2.1
        change (u.1-((g 0).1+(g 1).1)/2)^2+2*u.2^2+((g 1).1-(g 0).1)^2/2 = 1 at hSphere
        rw [ea,eb,ez,← ec] at hSphere
        nlinarith only [hSphere]
      rcases ha with hu | hℓ
      · exact ⟨⟨cf31COneTwoUpper31,hu⟩,⟨cf31COneTwoGround31 0,hg₀⟩,hap⟩
      · refine ⟨⟨cf31COneTwoLower31,hℓ⟩,⟨cf31COneTwoGround31 0,hg₀⟩,?_⟩
        intro en
        apply hap
        change cf31COneTwoParentAt31 w cf31COneTwoLower31 = g 0 at en
        have ebar : bar (g 0) = g 0 := by
          apply Prod.ext
          · rfl
          · change -(g 0).2 = (g 0).2
            have ez : (g 0).2 = 0 := hP.2.1
            rw [ez,neg_zero]
        have ep : bar (bar u) = u := by
          apply Prod.ext
          · rfl
          · change -(-u.2) = u.2
            exact neg_neg _
        have ee : bar u = g 0 := hP.1.symm.trans en
        exact ep.symm.trans ((congrArg bar ee).trans ebar)
    · exact ⟨⟨cf31COneTwoGround31 0,hg₀⟩,⟨cf31COneTwoGround31 1,hg₁⟩,e⟩

#print axioms cf31COneTwoThreeFactor_continuous31
#print axioms cf31COneTwoThreeFactor_injOn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
