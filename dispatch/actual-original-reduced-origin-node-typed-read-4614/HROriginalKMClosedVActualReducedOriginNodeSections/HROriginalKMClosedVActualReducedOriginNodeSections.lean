import HROriginalKMClosedVActualReducedSeparatedSections
import HROriginalKMClosedVNodePolynomialPair

/-! The original V₁ reduced section consists of its two actual
polynomial axes with equal constants, independently of its disjoint
Laurent section. This is the one-node local normalization condition. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
universe u
variable (K : Type u) [Field K]

abbrev ClosedVOriginNodeSections := (Polynomial K × Polynomial K) × ClosedVReferenceTorus K

def closedVOriginNodeDifference (z : ClosedVOriginNodeSections K) : K :=
  Polynomial.constantCoeff z.1.1 - Polynomial.constantCoeff z.1.2

theorem closedVOriginNodeDifference_surjective :
    Function.Surjective (closedVOriginNodeDifference K) := by
  intro a
  refine ⟨((Polynomial.C a,0),0),?_⟩
  simp [closedVOriginNodeDifference, Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero]

private abbrev AxisOne := ClosedVPivotPoly K ⧸ Ideal.span {closedVReducedAxisPart K 1}

private theorem nodeOne_ker :
    RingHom.ker (closedVNodePairRead K) = Ideal.span {closedVReducedAxisPart K 1} := by
  rw [closedVNodePairRead_ker]
  rfl

private def nodeOneAxisIncl : AxisOne K →+* Polynomial K × Polynomial K :=
  Ideal.Quotient.lift _ (closedVNodePairRead K) (fun _ hx => RingHom.mem_ker.mp ((nodeOne_ker K).ge hx))

private theorem nodeOneAxisIncl_injective : Function.Injective (nodeOneAxisIncl K) :=
  RingHom.lift_injective_of_ker_le_ideal _ (fun _ hx => RingHom.mem_ker.mp ((nodeOne_ker K).ge hx)) (nodeOne_ker K).le

private def nodeOneProductIncl : AxisOne K × ClosedVReferenceTorus K →+* ClosedVOriginNodeSections K :=
  ((nodeOneAxisIncl K).comp (RingHom.fst _ _)).prod (RingHom.snd _ _)

private theorem nodeOneProductIncl_injective : Function.Injective (nodeOneProductIncl K) := by
  intro x y h
  apply Prod.ext
  · exact nodeOneAxisIncl_injective K (congrArg Prod.fst h)
  · have h' := congrArg (fun w : ClosedVOriginNodeSections K => w.2) h
    exact h'

private theorem nodeOneProductIncl_range (z : ClosedVOriginNodeSections K) :
    z ∈ Set.range (nodeOneProductIncl K) ↔ closedVOriginNodeDifference K z = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨P,hP⟩ := Ideal.Quotient.mk_surjective x.1
    have h : (nodeOneProductIncl K x).1 ∈ Set.range (closedVNodePairRead K) := by
      refine ⟨P,?_⟩
      change closedVNodePairRead K P = nodeOneAxisIncl K x.1
      rw [← hP]
      rfl
    rw [closedVNodePairRead_range] at h
    exact sub_eq_zero.mpr h
  · intro h
    have h' : z.1 ∈ Set.range (closedVNodePairRead K) := by
      rw [closedVNodePairRead_range]
      exact sub_eq_zero.mp h
    obtain ⟨P,hP⟩ := h'
    exact ⟨(Ideal.Quotient.mk _ P,z.2),Prod.ext hP rfl⟩

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem closedVActualReducedOriginNodeSections :
    ∃ f : ClosedVActualReduced K c i hi 1 →+* ClosedVOriginNodeSections K,
      Function.Injective f ∧
      (∀ P, f (closedVActualReducedRead K c i hi 1 P) = (closedVNodePairRead K P, closedVToTorusPoly K 1 P)) ∧
      ∀ z, z ∈ Set.range f ↔ closedVOriginNodeDifference K z = 0 := by
  obtain ⟨E,hE⟩ := closedVActualReducedSeparatedSections K c i hi 1 (Or.inr (Or.inl rfl))
  let f := (nodeOneProductIncl K).comp E.toRingHom
  refine ⟨f,(nodeOneProductIncl_injective K).comp E.injective,?_,?_⟩
  · intro P
    change nodeOneProductIncl K (E (closedVActualReducedRead K c i hi 1 P)) = _
    rw [hE]
    rfl
  · intro z
    have h : z ∈ Set.range f ↔ z ∈ Set.range (nodeOneProductIncl K) := by
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨E x,rfl⟩
      · rintro ⟨x,rfl⟩
        refine ⟨E.symm x,?_⟩
        change nodeOneProductIncl K (E (E.symm x)) = nodeOneProductIncl K x
        rw [E.apply_symm_apply]
    exact h.trans (nodeOneProductIncl_range K z)

#print axioms closedVOriginNodeDifference_surjective
#print axioms closedVActualReducedOriginNodeSections
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
