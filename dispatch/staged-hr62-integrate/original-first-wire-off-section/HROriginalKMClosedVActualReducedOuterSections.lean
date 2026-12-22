import HROriginalKMClosedVActualReducedSeparatedSections
import HROriginalKMClosedVAxisPolynomial

/-! Both end original reduced V charts consist of precisely their
one axis and the disjoint first-ratio torus, with exact reads. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
universe u
variable (K : Type u) [Field K] (r : Fin 5)

def closedVOuterKilledAxis : Bool := if r=0 then false else true

private theorem reducedOuterAxis_eq (hr : r=0 ∨ r=4) :
    Ideal.span {closedVReducedAxisPart K r} = closedVAxisIdeal K (closedVOuterKilledAxis r) 0 := by
  rcases hr with h | h
  · subst r
    change Ideal.span {closedVp K} = closedVAxisIdeal K false 0
    simp only [closedVAxisIdeal, closedVAxisMark, map_zero, sub_zero, closedVp]
  · subst r
    change Ideal.span {closedVq K} = closedVAxisIdeal K true 0
    simp only [closedVAxisIdeal, closedVAxisMark, map_zero, sub_zero, closedVq]

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem closedVActualReducedOuterSections (hr : r=0 ∨ r=4) :
    ∃ F : ClosedVActualReduced K c i hi r ≃+* Polynomial K × ClosedVReferenceTorus K,
      ∀ P, F (closedVActualReducedRead K c i hi r P) =
        (closedVAxisRead K (closedVOuterKilledAxis r) 0 P,closedVToTorusPoly K r P) := by
  let hr' : r=0 ∨ r=1 ∨ r=4 := hr.imp id Or.inr
  obtain ⟨E,hE⟩ := closedVActualReducedSeparatedSections K c i hi r hr'
  let S := (Ideal.quotEquivOfEq (reducedOuterAxis_eq K r hr)).trans
    (closedVAxisPolynomialEquiv K (closedVOuterKilledAxis r) 0)
  refine ⟨E.trans (RingEquiv.prodCongr S (RingEquiv.refl _)),?_⟩
  intro P
  change (RingEquiv.prodCongr S (RingEquiv.refl (ClosedVReferenceTorus K)))
    (E (closedVActualReducedRead K c i hi r P)) = _
  rw [hE]
  apply Prod.ext
  · exact closedVAxisPolynomialEquiv_read K (closedVOuterKilledAxis r) 0 P
  · rfl

#print axioms closedVActualReducedOuterSections
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
