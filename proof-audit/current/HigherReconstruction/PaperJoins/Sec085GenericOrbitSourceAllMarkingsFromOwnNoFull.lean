import HigherReconstruction.PaperJoins.Sec085GenericOrbitSourceOwnThreeNoWindow

/-! The four exact orbit assertions on the two typed original sources.
The two own normalized three-dimensional data supply the no-window
consequence of their no-full-path result. All ordinary markings are
quantified on the package's own ordinary carriers. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.First.ActualOrbitSource85
open HHPrimitive HHPrimitive.COS PeifferBar PeifferBar.Adjoined
open ResidueDual Series FixedPhi.Ordinary IsLocalRing
universe u
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000
variable {k : Type u} [Field k] (X Y : First.ActualOrbitSource85 k)

def allMarkingOutcome85 {R : Type u} [Ring R] [Algebra k R] (J : Pack k R)
    (α : X.Ordinary ≃ₐ[k] R) (δ : Y.Ordinary ≃ₐ[k] R) : Prop :=
  (∀ γ : X.Ordinary ≃ₐ[k] R, First.family J (X.line J α) = First.family J (X.line J γ)) ∧
  (∀ γ : Y.Ordinary ≃ₐ[k] R, First.family J (Y.line J δ) = First.family J (Y.line J γ)) ∧
  Disjoint (First.family J (X.line J α)) (First.family J (Y.line J δ)) ∧
  (∀ β : R ≃ₐ[k] R, First.move J β (X.line J α) ≠ Y.line J δ)

theorem allMarkingsFromOwnNoFull85
    (a : ThreeInput X) (b : ThreeInput Y) (base : Block.RootCondition k)
    (cos : COS.HasEnvelope a.data.M a.data.m)
    (none : IsEmpty (COS.Zigzag X.Full Y.Full))
    {R : Type u} [Ring R] [Algebra k R] (J : Pack k R)
    (α : X.Ordinary ≃ₐ[k] R) (δ : Y.Ordinary ≃ₐ[k] R) :
    allMarkingOutcome85 X Y J α δ := by
  have nw := noWindowFromOwnFull85 X Y a b base cos none
  exact ⟨fun γ => everyMarkingSameOrbit X J α γ,
    fun γ => everyMarkingSameOrbit Y J δ γ,
    crossDisjoint X Y nw J α δ,fun β => crossNoEqualMark X Y nw J α δ β⟩

#print axioms allMarkingsFromOwnNoFull85
end HigherReconstruction.D5Contact.Formal.Geometry.First.ActualOrbitSource85
end
