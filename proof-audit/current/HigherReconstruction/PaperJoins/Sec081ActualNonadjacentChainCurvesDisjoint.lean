import HROriginalKMClosedVChainBranchCartesian

/-! The nonadjacent chain curves are disjoint in the actual original
residue fibre. The proof uses all six actual fibre chart opens and
the existing Cartesian range restrictions, not a graph imposed on
abstract vertices. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre HROriginalKMClosedAdjacentVPair
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 700000
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem originalChainPointOnlyOwnTwoCharts81 (j : Fin 4)
    (x : HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1.markedP1 K)
    (a : Option (Fin 5))
    (h : x ∈ (closedVChainBranchToActualFibre K c i hi j).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base) :
    a = some j.castSucc ∨ a = some j.succ := by
  by_contra hn
  push_neg at hn
  rw [closedVChainBranch_other_inverseEmpty K c i hi j a hn.1 hn.2] at h
  exact h

theorem originalNonadjacentChainCurvesDisjoint81 (j l : Fin 4)
    (hsep : j.val + 1 < l.val ∨ l.val + 1 < j.val) :
    Disjoint (Set.range (closedVChainBranchToActualFibre K c i hi j).base)
      (Set.range (closedVChainBranchToActualFibre K c i hi l).base) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  obtain ⟨x,hx⟩ := hz
  obtain ⟨y,hy⟩ := hw
  obtain ⟨a,w,hwa⟩ := publishedCompletedNamedFibreChart_cover K c i hi (residue c) z
  have hx' : x ∈ (closedVChainBranchToActualFibre K c i hi j).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base :=
    ⟨w,hwa.trans hx.symm⟩
  have hy' : y ∈ (closedVChainBranchToActualFibre K c i hi l).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base :=
    ⟨w,hwa.trans hy.symm⟩
  rcases originalChainPointOnlyOwnTwoCharts81 K c i hi j x a hx' with hJ | hJ
  · rcases originalChainPointOnlyOwnTwoCharts81 K c i hi l y a hy' with hL | hL
    · have e := congrArg Fin.val (Option.some.inj (hJ.symm.trans hL))
      change j.val = l.val at e
      omega
    · have e := congrArg Fin.val (Option.some.inj (hJ.symm.trans hL))
      change j.val = l.val + 1 at e
      omega
  · rcases originalChainPointOnlyOwnTwoCharts81 K c i hi l y a hy' with hL | hL
    · have e := congrArg Fin.val (Option.some.inj (hJ.symm.trans hL))
      change j.val + 1 = l.val at e
      omega
    · have e := congrArg Fin.val (Option.some.inj (hJ.symm.trans hL))
      change j.val + 1 = l.val + 1 at e
      omega

#print axioms originalNonadjacentChainCurvesDisjoint81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
