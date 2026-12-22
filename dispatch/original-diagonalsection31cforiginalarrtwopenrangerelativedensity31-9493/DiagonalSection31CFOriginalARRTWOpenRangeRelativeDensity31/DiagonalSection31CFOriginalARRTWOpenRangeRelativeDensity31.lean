import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31

/-! The literal ordered-open ellipsoid range is dense on any given
ambient open restriction of the original ARRTW range closure. This
is relative density in the existing product and closure, not inward
density in a chosen chart, and no model of the boundary is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Topology

variable {b m : ℕ}

/-- The codomain has the actual induced ellipsoid-product topology.
The source is the part of the original closure lying in the same
ambient open set. -/
theorem cf31ARRTWOriginalOpenRange_denseOnOpenClosure31
    (O : Set (CF31ARRTWEllipsoidProduct31 b m)) (hO : IsOpen O) :
    let X := cf31ARRTWOpenEllipsoidClosure31 b m
    let E := {w : X | w.val ∈ O}
    let A := Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=m))
    closure {w : E | w.val.val ∈ A} = Set.univ := by
  intro X E A
  apply Set.eq_univ_of_forall
  intro w
  apply mem_closure_iff.mpr
  intro V hV hwV
  obtain ⟨V₁,hV₁,e₁⟩ := isOpen_induced_iff.mp hV
  obtain ⟨V₂,hV₂,e₂⟩ := isOpen_induced_iff.mp hV₁
  have hw₁ : w.val ∈ V₁ := by
    change w ∈ (Subtype.val : E → X) ⁻¹' V₁
    rw [e₁]
    exact hwV
  have hw₂ : w.val.val ∈ V₂ := by
    change w.val ∈ (Subtype.val : X → CF31ARRTWEllipsoidProduct31 b m) ⁻¹' V₂
    rw [e₂]
    exact hw₁
  have hw_c : w.val.val ∈ closure A := w.val.property
  obtain ⟨u,hu,huA⟩ := mem_closure_iff.mp hw_c (V₂ ∩ O) (hV₂.inter hO) ⟨hw₂,w.property⟩
  let v : X := ⟨u,subset_closure huA⟩
  let v' : E := ⟨v,hu.2⟩
  refine ⟨v',?_,huA⟩
  rw [← e₁]
  change v ∈ V₁
  rw [← e₂]
  exact hu.1

#print axioms cf31ARRTWOriginalOpenRange_denseOnOpenClosure31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
