import HROriginalKMClosedVChainBranchCartesian
import HROriginalKMClosedFirstRatioCartesian
import HROriginalKMClosedFibreActualComponentIncidence
import HigherReconstruction.PaperJoins.Sec081ActualClosedFibreLocalAxisIntersections

/-! Actual global neighbouring-chain intersections. A common point of
the two marked P¹'s lies in a common original fibre chart; its inverse
images are in the precise named affine halves by their Cartesian
restrictions. The literal opposite-axis calculation identifies the
common point with the existing original node. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre HROriginalKMClosedAdjacentVPair
open HROriginalKMClosedSixthMixedLaurent HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem actualChainOwnChartsAtIntersection81 (j : Fin 4) (p : markedP1 K)
    (a : Option (Fin 5))
    (h : (closedVChainBranchToActualFibre K c i hi j).base p ∈
       Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base) :
    a = some j.castSucc ∨ a = some j.succ := by
  by_contra hn
  push_neg at hn
  have H : p ∈ (closedVChainBranchToActualFibre K c i hi j).base ⁻¹'
    Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base := h
  rw [closedVChainBranch_other_inverseEmpty K c i hi j a hn.1 hn.2] at H
  exact H

theorem actualTwoOriginalChartPointLifts81 {A B X Y C Z : Scheme.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) (J : C ⟶ Z) [IsOpenImmersion J]
    (a : A ⟶ X) (b : B ⟶ Y) (l : A ⟶ C) (r : B ⟶ C)
    (ha : Set.range a.base = f.base ⁻¹' Set.range J.base)
    (hb : Set.range b.base = g.base ⁻¹' Set.range J.base)
    (hl : a ≫ f = l ≫ J) (hr : b ≫ g = r ≫ J)
    (p : X) (q : Y) (z : Z) (hf : f.base p = z) (hg : g.base q = z)
    (hz : z ∈ Set.range J.base) :
    ∃ u : A, ∃ v : B, a.base u = p ∧ b.base v = q ∧ l.base u = r.base v := by
  have hp : p ∈ Set.range a.base := by
    rw [ha]
    change f.base p ∈ Set.range J.base
    rwa [hf]
  have hq : q ∈ Set.range b.base := by
    rw [hb]
    change g.base q ∈ Set.range J.base
    rwa [hg]
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  have e₁ := congrArg (fun m : A ⟶ Z => m.base u) hl
  have e₂ := congrArg (fun m : B ⟶ Z => m.base v) hr
  simp only [Scheme.comp_base_apply,hu,hf] at e₁
  simp only [Scheme.comp_base_apply,hv,hg] at e₂
  exact ⟨u,v,hu,hv,J.isOpenEmbedding.injective (e₁.symm.trans e₂)⟩

theorem originalActualAdjacentChainOnlyLiteralNode81 (s : Fin 3)
    (z : publishedCompletedFieldFibre K c i hi (residue c))
    (hz₁ : z ∈ Set.range (closedVChainBranchToActualFibre K c i hi s.castSucc).base)
    (hz₂ : z ∈ Set.range (closedVChainBranchToActualFibre K c i hi s.succ).base) :
    z = (closedVMarkedLinePoint K true 0 ≫
      closedVChainBranchToActualFibre K c i hi s.castSucc).base
        (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K) := by
  obtain ⟨p,hp⟩ := hz₁
  obtain ⟨q,hq⟩ := hz₂
  obtain ⟨a,w,hw⟩ := publishedCompletedNamedFibreChart_cover K c i hi (residue c) z
  have hJ : (closedVChainBranchToActualFibre K c i hi s.castSucc).base p ∈
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base :=
    ⟨w,hw.trans hp.symm⟩
  have hQ : (closedVChainBranchToActualFibre K c i hi s.succ).base q ∈
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base :=
    ⟨w,hw.trans hq.symm⟩
  have ha : a = some s.castSucc.succ := by
    rcases actualChainOwnChartsAtIntersection81 K c i hi s.castSucc p a hJ with hL | hR
    · rcases actualChainOwnChartsAtIntersection81 K c i hi s.succ q a hQ with e | e
      · have n := congrArg Fin.val (Option.some.inj (hL.symm.trans e))
        change s.val = s.val+1 at n
        omega
      · have n := congrArg Fin.val (Option.some.inj (hL.symm.trans e))
        change s.val = s.val+1+1 at n
        omega
    · exact hR
  subst a
  let J := publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some s.castSucc.succ)
  letI : IsOpenImmersion J := publishedCompletedNamedFibreChart_open K c i hi (residue c) _
  have HR : Set.range (lineInclude K false).base =
      (closedVChainBranchToActualFibre K c i hi s.succ).base ⁻¹' Set.range J.base :=
    closedVChainBranch_left_inverseRange K c i hi s.succ
  have hright : lineInclude K false ≫ closedVChainBranchToActualFibre K c i hi s.succ =
      closedVChainBranchLeftMap K c i hi s.succ ≫ J :=
    closedVChainBranchToActualFibre_left K c i hi s.succ
  obtain ⟨u,v,hu,hv,he⟩ := actualTwoOriginalChartPointLifts81
    (closedVChainBranchToActualFibre K c i hi s.castSucc)
    (closedVChainBranchToActualFibre K c i hi s.succ) J
    (lineInclude K true) (lineInclude K false)
    (closedVChainBranchRightMap K c i hi s.castSucc) (closedVChainBranchLeftMap K c i hi s.succ)
    (closedVChainBranch_right_inverseRange K c i hi s.castSucc) HR
    (closedVChainBranchToActualFibre_right K c i hi s.castSucc) hright p q z hp hq ⟨w,hw⟩
  have hnode := originalActualOppositeAxisPointReads81 K c i hi s.castSucc.succ true 0 0
    (closedVRightAxis_kills K s.castSucc) (closedVLeftAxis_kills K s.succ) u v he
  rw [← hp, ← hu, hnode.1]
  simp only [closedVMarkedLinePoint,Scheme.comp_base_apply]

#print axioms actualTwoOriginalChartPointLifts81
#print axioms originalActualAdjacentChainOnlyLiteralNode81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
