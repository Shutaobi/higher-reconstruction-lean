import HROriginalKMClosedVActualReduction
import HROriginalKMClosedVParallelNodeKernel
import HROriginalKMClosedVParallelNodeSections

/-! The two original middle reduced chart rings inject into the
product of the three actual branch section rings. Its image
is exactly the kernel of the two node differences, and those
differences are onto K×K. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMClosedVPolynomial
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K]

def closedVParallelNodeIndex (j : Bool) : Fin 5 := if j then 2 else 3

def closedVParallelNodeDifference (z : Polynomial K × (Polynomial K × Polynomial K)) : K × K :=
  (closedVPointValue K 0 z.1 - closedVPointValue K 0 z.2.1,
    closedVPointValue K 1 z.1 - closedVPointValue K 0 z.2.2)

theorem closedVParallelNodeDifference_surjective : Function.Surjective (closedVParallelNodeDifference K) := by
  rintro ⟨a,b⟩
  refine ⟨(0,(Polynomial.C (-a),Polynomial.C (-b))),?_⟩
  change (closedVPointValue K 0 0 - closedVPointValue K 0 (Polynomial.C (-a)),
    closedVPointValue K 1 0 - closedVPointValue K 0 (Polynomial.C (-b))) = _
  simp only [map_zero, closedVPointValue_C, zero_sub, neg_neg]

private theorem parallelNodeKernel_exact (j : Bool) :
    RingHom.ker (closedVParallelNodeRead K j) =
      Ideal.span {closedVReducedEquation (closedVParallelNodeIndex j) (closedVp K) (closedVq K)} := by
  cases j
  · exact closedVReducedModelThree_ker K
  · exact closedVReducedModelTwo_ker K

private def parallelNodeModelSections (j : Bool) :
    ClosedVReducedPolyRing K (closedVParallelNodeIndex j) →+* Polynomial K × (Polynomial K × Polynomial K) :=
  Ideal.Quotient.lift _ (closedVParallelNodeRead K j)
    (fun _ hx => RingHom.mem_ker.mp ((parallelNodeKernel_exact K j).ge hx))

private theorem parallelNodeModelSections_injective (j : Bool) :
    Function.Injective (parallelNodeModelSections K j) :=
  RingHom.lift_injective_of_ker_le_ideal _
    (fun _ hx => RingHom.mem_ker.mp ((parallelNodeKernel_exact K j).ge hx)) (parallelNodeKernel_exact K j).le

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1) (j : Bool)

def closedVActualReducedNodalSections :
    ClosedVActualReduced K c i hi (closedVParallelNodeIndex j) →+* Polynomial K × (Polynomial K × Polynomial K) :=
  (parallelNodeModelSections K j).comp (closedVActualReducedEquiv K c i hi (closedVParallelNodeIndex j)).symm.toRingHom

theorem closedVActualReducedNodalSections_read (P : ClosedVPivotPoly K) :
    closedVActualReducedNodalSections K c i hi j
      (closedVActualReducedRead K c i hi (closedVParallelNodeIndex j) P) = closedVParallelNodeRead K j P := by
  let E := closedVActualReducedEquiv K c i hi (closedVParallelNodeIndex j)
  have h : E (Ideal.Quotient.mk _ P) = closedVActualReducedRead K c i hi (closedVParallelNodeIndex j) P :=
    closedVActualReducedEquiv_reads K c i hi (closedVParallelNodeIndex j) P
  change parallelNodeModelSections K j
    (E.symm (closedVActualReducedRead K c i hi (closedVParallelNodeIndex j) P)) = _
  rw [← h, E.symm_apply_apply]
  rfl

theorem closedVActualReducedNodalSections_injective : Function.Injective (closedVActualReducedNodalSections K c i hi j) :=
  (parallelNodeModelSections_injective K j).comp (closedVActualReducedEquiv K c i hi (closedVParallelNodeIndex j)).symm.injective

theorem closedVActualReducedNodalSections_range (z : Polynomial K × (Polynomial K × Polynomial K)) :
    z ∈ Set.range (closedVActualReducedNodalSections K c i hi j) ↔ closedVParallelNodeDifference K z = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    let E := closedVActualReducedEquiv K c i hi (closedVParallelNodeIndex j)
    have hs : Function.Surjective (Ideal.Quotient.mk (Ideal.span
        {closedVReducedEquation (closedVParallelNodeIndex j) (closedVp K) (closedVq K)})) :=
      Ideal.Quotient.mk_surjective
    obtain ⟨P,hP⟩ := hs (E.symm x)
    have hx : closedVActualReducedRead K c i hi (closedVParallelNodeIndex j) P = x := by
      have he : E (Ideal.Quotient.mk _ P) = closedVActualReducedRead K c i hi (closedVParallelNodeIndex j) P :=
        closedVActualReducedEquiv_reads K c i hi (closedVParallelNodeIndex j) P
      rw [← he, hP, E.apply_symm_apply]
    rw [← hx, closedVActualReducedNodalSections_read]
    exact Prod.ext (sub_eq_zero.mpr (closedVParallelNode_value K j 0 P))
      (sub_eq_zero.mpr (closedVParallelNode_value K j 1 P))
  · rcases z with ⟨G,A,B⟩
    intro h
    have hA : closedVPointValue K 0 A = closedVPointValue K 0 G :=
      (sub_eq_zero.mp (congrArg Prod.fst h)).symm
    have hB : closedVPointValue K 0 B = closedVPointValue K 1 G :=
      (sub_eq_zero.mp (congrArg Prod.snd h)).symm
    obtain ⟨P,hG,hA',hB'⟩ := closedVParallelNode_sections K j G A B hA hB
    refine ⟨closedVActualReducedRead K c i hi (closedVParallelNodeIndex j) P,?_⟩
    rw [closedVActualReducedNodalSections_read]
    exact Prod.ext hG (Prod.ext hA' hB')

#print axioms closedVParallelNodeDifference_surjective
#print axioms closedVActualReducedNodalSections_read
#print axioms closedVActualReducedNodalSections_injective
#print axioms closedVActualReducedNodalSections_range
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
