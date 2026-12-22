import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualOriginalLeafTailRead31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalFactorProjectionInj31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalParentConjugate31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalChartRatiosNeighborhood31

/-! On the fixed native chart neighborhood, two actual tuples
with the same original child center/radius parameters are the
same complete compactified configuration. Native recursive
reinsertion proves this first on the fixed tree factors; the
proved original positive-ancestor read supplies every other
retained factor. This uses no new topology on the parameter image. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWCanonicalOriginalEdge31 (w₀ : CF31ARRTWEllipsoidProduct31 b n) :=
  Σ (P : {P : CF31ARRTWRetainedSubset31 b n // P.val ∈ cf31ARRTWCanonicalNestedFamily31 w₀}),
    {C // C ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w₀) P.val.val}

def cf31ARRTWChartActualEdgeParameters31 (w₀ w : CF31ARRTWEllipsoidProduct31 b n)
    (E : cf31ARRTWCanonicalOriginalEdge31 w₀) : CF31MagnifyingStep :=
  let B := E.1.val
  let C := E.2.val
  let h := (cf31ARRTWOriginalChildren_proper31 _ _ _ E.2.property).2.1
  (cf31ARRTWChildCenterIn31 B C h w,cf31ARRTWActualChildRadiusAll31 w B C h)

theorem cf31ARRTWChartActualEdgeParameters_locallyInj31
    (w₀ : CF31ARRTWEllipsoidProduct31 b n) (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n) :
    ∃ O : Set (CF31ARRTWEllipsoidProduct31 b n), IsOpen O ∧ w₀ ∈ O ∧
      Set.InjOn (cf31ARRTWChartActualEdgeParameters31 w₀) (O ∩ cf31ARRTWOpenEllipsoidClosure31 b n) := by
  classical
  let F := cf31ARRTWCanonicalNestedFamily31 w₀
  obtain ⟨O,hO,hy,hI⟩ := cf31ARRTWCanonicalFactorProjection_locallyInj31 w₀ hw₀
  refine ⟨O,hO,hy,?_⟩
  intro w hw v hv eq
  have hh (C : Finset (CFDoubleLabels31 b n)) (ne : C.Nonempty) (hC : C ∈ F) (proper : C ≠ Finset.univ) :=
    cf31ARRTWOriginalParent_existsUnique31 F (cf31ARRTWCanonicalNestedFamily_root31 w₀)
      (fun A hA B hB => cf31ARRTWCanonicalNestedFamily_laminar31 w₀ A B hA hB) C hC ne proper
  let a (C : Finset (CFDoubleLabels31 b n)) : CF31MagnifyingStep :=
    if h : ∃ E : cf31ARRTWCanonicalOriginalEdge31 w₀, E.2.val = C
    then cf31ARRTWChartActualEdgeParameters31 w₀ w (Classical.choose h) else 0
  have exactW (B : CF31ARRTWRetainedSubset31 b n) (hB : B.val ∈ F)
      (C : Finset (CFDoubleLabels31 b n)) (hC : C ∈ cf31ARRTWOriginalChildren31 F B.val) :
      a C = cf31ARRTWChartActualEdgeParameters31 w₀ w ⟨⟨B,hB⟩,⟨C,hC⟩⟩ := by
    let E : cf31ARRTWCanonicalOriginalEdge31 w₀ := ⟨⟨B,hB⟩,⟨C,hC⟩⟩
    have he : ∃ J : cf31ARRTWCanonicalOriginalEdge31 w₀, J.2.val = C := ⟨E,rfl⟩
    have readA : a C = cf31ARRTWChartActualEdgeParameters31 w₀ w (Classical.choose he) := dif_pos he
    let J := Classical.choose he
    have hJ : J.2.val = C := Classical.choose_spec he
    have hJ' : C ∈ cf31ARRTWOriginalChildren31 F J.1.val.val := hJ ▸ J.2.property
    have c := (cf31ARRTWOriginalChildren_mem31 F B.val C).mp hC
    have cn : C.Nonempty := cf31ARRTWCanonicalMaximalChild_nonempty31 w₀ B C hC
    have proper : C ≠ Finset.univ := fun e => (ssubset_iff_subset_ne.mp c.2.1).2
      (Finset.Subset.antisymm (ssubset_iff_subset_ne.mp c.2.1).1 (e.symm ▸ Finset.subset_univ B.val))
    obtain ⟨P,_,uniq⟩ := hh C cn c.1 proper
    have e : J.1.val.val = B.val := (uniq _ ⟨J.1.property,hJ'⟩).trans (uniq _ ⟨hB,hC⟩).symm
    have hpair (E J : cf31ARRTWCanonicalOriginalEdge31 w₀) (h₁ : J.1 = E.1)
        (h₂ : J.2.val = E.2.val) : J = E := by
      rcases E with ⟨P,C⟩
      rcases J with ⟨Q,D⟩
      change Q = P at h₁
      subst Q
      have x : D = C := Subtype.ext h₂
      subst D
      rfl
    have heq : J = E := hpair E J (Subtype.ext (Subtype.ext e)) hJ
    exact readA.trans (congrArg (cf31ARRTWChartActualEdgeParameters31 w₀ w) heq)
  have exactV (B : CF31ARRTWRetainedSubset31 b n) (hB : B.val ∈ F)
      (C : Finset (CFDoubleLabels31 b n)) (hC : C ∈ cf31ARRTWOriginalChildren31 F B.val) :
      a C = cf31ARRTWChartActualEdgeParameters31 w₀ v ⟨⟨B,hB⟩,⟨C,hC⟩⟩ :=
    (exactW B hB C hC).trans (congrFun eq ⟨⟨B,hB⟩,⟨C,hC⟩⟩)
  apply hI hw hv
  funext B
  apply Subtype.ext
  funext j
  exact (cf31ARRTWActualOriginalLeafTail_read31 w₀ w hw.2 a exactW B.val B.property j).symm.trans
    (cf31ARRTWActualOriginalLeafTail_read31 w₀ v hv.2 a exactV B.val B.property j)

#print axioms cf31ARRTWChartActualEdgeParameters_locallyInj31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
