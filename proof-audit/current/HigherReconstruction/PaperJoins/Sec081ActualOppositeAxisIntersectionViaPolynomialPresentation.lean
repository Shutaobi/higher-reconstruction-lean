import HigherReconstruction.PaperJoins.Sec081ActualClosedFibreLocalAxisIntersections
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! Scheme-theoretic intersections through the literal surjective
polynomial presentation of the original closed V chart. The sum of
the two opposite-axis ideals has quotient K. The kernel preimages
of both genuine axis maps are exactly these ideals under the same
surjective original polynomial read. Thus correspondence of ideals
under a surjection identifies the actual scheme intersection with
Spec K; no heavy concrete tensor quotient type is re-elaborated. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
variable (K : Type u) [Field K]

theorem originalOppositeAxisPolynomialIntersectionReduced81 (b : Bool) (a d : K) :
    ∃ E : ClosedVPivotPoly K ⧸ (closedVAxisIdeal K b a ⊔ closedVAxisIdeal K (!b) d) ≃+* K,
      ∀ k : K, E (Ideal.Quotient.mk _ (MvPolynomial.C k)) = k := by
  let J : Ideal (ClosedVPivotPoly K) := closedVAxisIdeal K b a ⊔ closedVAxisIdeal K (!b) d
  let f : ClosedVPivotPoly K →+* K :=
    MvPolynomial.eval₂Hom (RingHom.id K) (fun j => if j = b then a else d)
  have hC (k : K) : f (MvPolynomial.C k) = k := MvPolynomial.eval₂Hom_C _ _ _
  have hB : f (MvPolynomial.X b) = a := by
    change MvPolynomial.eval₂Hom (RingHom.id K) (fun j : Bool => if j=b then a else d)
      (MvPolynomial.X b) = a
    rw [MvPolynomial.eval₂Hom_X',if_pos rfl]
  have hN : f (MvPolynomial.X (!b)) = d := by
    change MvPolynomial.eval₂Hom (RingHom.id K) (fun j : Bool => if j=b then a else d)
      (MvPolynomial.X (!b)) = d
    rw [MvPolynomial.eval₂Hom_X',if_neg (by cases b <;> decide)]
  have hle : J ≤ RingHom.ker f := by
    apply sup_le
    · change Ideal.span {closedVAxisMark K b a} ≤ RingHom.ker f
      apply Ideal.span_le.mpr
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      apply RingHom.mem_ker.mpr
      rw [closedVAxisMark,map_sub,hB,hC,sub_self]
    · change Ideal.span {closedVAxisMark K (!b) d} ≤ RingHom.ker f
      apply Ideal.span_le.mpr
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      apply RingHom.mem_ker.mpr
      rw [closedVAxisMark,map_sub,hN,hC,sub_self]
  let m := Ideal.Quotient.mk J
  have hb : m (MvPolynomial.X b) = m (MvPolynomial.C a) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (show closedVAxisIdeal K b a ≤ J from le_sup_left)
    change closedVAxisMark K b a ∈ Ideal.span {closedVAxisMark K b a}
    exact Ideal.subset_span (Set.mem_singleton _)
  have hd : m (MvPolynomial.X (!b)) = m (MvPolynomial.C d) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (show closedVAxisIdeal K (!b) d ≤ J from le_sup_right)
    change closedVAxisMark K (!b) d ∈ Ideal.span {closedVAxisMark K (!b) d}
    exact Ideal.subset_span (Set.mem_singleton _)
  let g := m.comp (MvPolynomial.C : K →+* ClosedVPivotPoly K)
  have he : m = g.comp f := by
    apply MvPolynomial.ringHom_ext
    · intro k
      change m (MvPolynomial.C k) = m (MvPolynomial.C (f (MvPolynomial.C k)))
      rw [hC]
    · intro j
      change m (MvPolynomial.X j) = m (MvPolynomial.C (f (MvPolynomial.X j)))
      by_cases hj : j = b
      · subst j
        rw [hB,hb]
      · have hv : j = !b := by cases b <;> cases j <;> simp_all
        subst j
        rw [hN,hd]
  have hge : RingHom.ker f ≤ J := by
    intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m z = 0
    rw [he,RingHom.comp_apply,RingHom.mem_ker.mp hz,map_zero]
  have hJ : J = RingHom.ker f := le_antisymm hle hge
  have hf : Function.Surjective f := fun k => ⟨MvPolynomial.C k,hC k⟩
  refine ⟨(Ideal.quotEquivOfEq hJ).trans (RingHom.quotientKerEquivOfSurjective hf),?_⟩
  intro k
  change RingHom.quotientKerEquivOfSurjective hf
    (Ideal.Quotient.mk _ (MvPolynomial.C k)) = k
  rw [RingHom.quotientKerEquivOfSurjective_apply_mk,hC]

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualNodePresentationRing81 (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

theorem originalActualAxisPresentationRead81 (r : Fin 5) (b : Bool) (a : K)
    (h : ActualAxisKills81 K r b a) (z : ClosedVPivotPoly K) :
    actualAxisChartRead81 K c i hi r b a h (closedVActualPolynomialRead K c i hi r z) =
      closedOrdinaryPolynomialToLine K (closedVAxisRead K b a z) := by
  change closedOrdinaryPolynomialToLine K
    (closedVActualBranchRead K c i hi r (closedVAxisRead K b a) h
      (closedVActualPolynomialRead K c i hi r z)) = _
  rw [closedVActualBranchRead_poly]

theorem originalActualAxisKernelPreimage81 (r : Fin 5) (b : Bool) (a : K)
    (h : ActualAxisKills81 K r b a) (z : ClosedVPivotPoly K) :
    actualAxisChartRead81 K c i hi r b a h (closedVActualPolynomialRead K c i hi r z) = 0 ↔
      z ∈ closedVAxisIdeal K b a := by
  rw [originalActualAxisPresentationRead81, ← closedVAxisRead_ker]
  change closedOrdinaryPolynomialToLine K (closedVAxisRead K b a z) = 0 ↔
    closedVAxisRead K b a z = 0
  constructor
  · intro he
    apply (closedOrdinaryPolynomialLineEquiv K).injective
    change closedOrdinaryPolynomialToLine K (closedVAxisRead K b a z) =
      closedOrdinaryPolynomialToLine K 0
    rw [he,map_zero]
  · intro he
    rw [he,map_zero]

theorem originalActualOppositeAxisPresentationIntersection81 (r : Fin 5) (b : Bool) (a d : K)
    (ha : ActualAxisKills81 K r b a) (hd : ActualAxisKills81 K r (!b) d) :
    (∃ E : ClosedVPivotPoly K ⧸ (closedVAxisIdeal K b a ⊔ closedVAxisIdeal K (!b) d) ≃+* K,
      ∀ k : K, E (Ideal.Quotient.mk _ (MvPolynomial.C k)) = k) ∧
    Function.Surjective (closedVActualPolynomialRead K c i hi r) ∧
    (∀ z : ClosedVPivotPoly K,
      actualAxisChartRead81 K c i hi r b a ha (closedVActualPolynomialRead K c i hi r z) = 0 ↔
      z ∈ closedVAxisIdeal K b a) ∧
    ∀ z : ClosedVPivotPoly K,
      actualAxisChartRead81 K c i hi r (!b) d hd (closedVActualPolynomialRead K c i hi r z) = 0 ↔
      z ∈ closedVAxisIdeal K (!b) d :=
  ⟨originalOppositeAxisPolynomialIntersectionReduced81 K b a d,
    closedVActualPolynomialRead_surjective K c i hi r,
    originalActualAxisKernelPreimage81 K c i hi r b a ha,
    originalActualAxisKernelPreimage81 K c i hi r (!b) d hd⟩

#print axioms originalOppositeAxisPolynomialIntersectionReduced81
#print axioms originalActualAxisPresentationRead81
#print axioms originalActualAxisKernelPreimage81
#print axioms originalActualOppositeAxisPresentationIntersection81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
