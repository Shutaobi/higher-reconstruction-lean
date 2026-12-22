import HROriginalKMClosedReducedCRT
import HROriginalKMClosedVTorusFactor

/-! On r=0,1,4 the disjoint binomial factor in the true reduced
chart is exactly the same marked Laurent torus, including the
whole polynomial read. Thus those three charts add no second
branch of the first-ratio component. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMClosedVPolynomial
universe u
variable (K : Type u) [Field K] (r : Fin 5)

private def closedVSeparatedWholeFactor : ClosedVPivotPoly K :=
  if r=1 then closedVp K^2*closedVq K else closedVReducedAxisPart K r

private theorem closedVSeparatedWholeFactor_read (hr : r=0 ∨ r=1 ∨ r=4) :
    closedVPrincipalEquation r (closedVp K) (closedVq K) =
      closedVSeparatedWholeFactor K r * closedVReducedSeparatedBranch K r := by
  rcases hr with he | he | he <;> subst r
  · change closedVp K*(1-closedVp K^2*closedVq K^3) = closedVp K*(1-(closedVp K*closedVq K^3)*closedVp K)
    ring
  · change closedVp K^2*closedVq K*(1-closedVp K*closedVq K^2) =
      closedVp K^2*closedVq K*(1-closedVq K*closedVv K)
    unfold closedVv
    ring
  · rfl

private theorem closedVSeparatedWholeFactor_dvd (hr : r=0 ∨ r=1 ∨ r=4) :
    closedVSeparatedWholeFactor K r ∣ closedVv K ^ 2 := by
  rcases hr with he | he | he <;> subst r
  · refine ⟨closedVp K*closedVq K^2, ?_⟩
    change (closedVp K*closedVq K)^2 = closedVp K*(closedVp K*closedVq K^2)
    ring
  · refine ⟨closedVq K, ?_⟩
    change (closedVp K*closedVq K)^2 = (closedVp K^2*closedVq K)*closedVq K
    ring
  · refine ⟨closedVp K^2*closedVq K, ?_⟩
    change (closedVp K*closedVq K)^2 = closedVq K*(closedVp K^2*closedVq K)
    ring

private theorem closedVSeparatedProduct_dvd (hr : r=0 ∨ r=1 ∨ r=4) :
    closedVv K ∣ closedVReducedAxisMult K r * closedVReducedAxisPart K r := by
  rcases hr with he | he | he <;> subst r
  · refine ⟨closedVp K * closedVq K^2, ?_⟩
    change (closedVp K*closedVq K^3)*closedVp K = closedVv K*(closedVp K*closedVq K^2)
    unfold closedVv; ring
  · refine ⟨closedVq K, ?_⟩
    exact mul_comm _ _
  · refine ⟨closedVp K, ?_⟩
    change closedVp K^2*closedVq K = closedVv K*closedVp K
    unfold closedVv; ring

private theorem closedVReducedSeparatedV_unit (hr : r=0 ∨ r=1 ∨ r=4) :
    IsUnit (closedVTorusFactorMk K (closedVReducedSeparatedBranch K r) (closedVv K)) := by
  let b := closedVReducedSeparatedBranch K r
  let F := closedVTorusFactorMk K b
  have hb : F b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change F (1 - closedVReducedAxisMult K r * closedVReducedAxisPart K r) = 0 at hb
  rw [F.map_sub, F.map_one, sub_eq_zero] at hb
  have hu : IsUnit (F (closedVReducedAxisMult K r * closedVReducedAxisPart K r)) := by
    rw [← hb]
    exact isUnit_one
  exact isUnit_of_dvd_unit (map_dvd F (closedVSeparatedProduct_dvd K r hr)) hu

def closedVReducedSeparatedTorusEquiv (hr : r=0 ∨ r=1 ∨ r=4) :
    ClosedVTorusFactorQuot K (closedVReducedSeparatedBranch K r) ≃+* ClosedVReferenceTorus K :=
  (closedVFactorTorusEquiv K r (closedVReducedSeparatedBranch K r) (closedVSeparatedWholeFactor K r)
    (closedVSeparatedWholeFactor_read K r hr) (closedVReducedSeparatedV_unit K r hr)
    (closedVSeparatedWholeFactor_dvd K r hr)).trans (closedVActualTorusEquiv K r)

theorem closedVReducedSeparatedTorusEquiv_read (hr : r=0 ∨ r=1 ∨ r=4) (P : ClosedVPivotPoly K) :
    closedVReducedSeparatedTorusEquiv K r hr
      (closedVTorusFactorMk K (closedVReducedSeparatedBranch K r) P) = closedVToTorusPoly K r P := by
  change closedVActualTorusEquiv K r (closedVFactorTorusEquiv K r (closedVReducedSeparatedBranch K r)
    (closedVSeparatedWholeFactor K r) (closedVSeparatedWholeFactor_read K r hr)
    (closedVReducedSeparatedV_unit K r hr) (closedVSeparatedWholeFactor_dvd K r hr)
    (closedVTorusFactorMk K (closedVReducedSeparatedBranch K r) P)) = _
  rw [closedVFactorTorusEquiv_read, closedVActualTorusEquiv_read]

#print axioms closedVReducedSeparatedTorusEquiv
#print axioms closedVReducedSeparatedTorusEquiv_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
