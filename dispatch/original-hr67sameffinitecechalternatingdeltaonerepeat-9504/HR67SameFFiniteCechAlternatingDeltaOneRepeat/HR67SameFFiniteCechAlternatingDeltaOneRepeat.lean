import HigherReconstruction.HR67SameFFiniteCechAlternatingDeltaOneAdjacent
import HigherReconstruction.HR67SameFFiniteCechAlternatingDeltaOneOuter

/-! Exact degree-one differential comparison on repeated triples of the
original finite cover. All cases use the same old O restrictions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechTupleODeltaOne_repeat (f : X ⟶ Spec R)
    (x : Slots (NativeSameFFiniteCechOSections X) 1)
    (v : Fin 3 → Fin (nativeSameFFiniteAffineSize X)) (hv : ¬ Function.Injective v) :
    nativeSameFFiniteCechTupleODelta f (fun w => nativeSameFFiniteCechAlternatingTuple x w) v = 0 := by
  by_cases h₀₁ : v 0 = v 1
  · exact nativeSameFFiniteCechTupleODeltaOne_repeatLeft f x v h₀₁
  by_cases h₁₂ : v 1 = v 2
  · exact nativeSameFFiniteCechTupleODeltaOne_repeatRight f x v h₁₂
  by_cases h₀₂ : v 0 = v 2
  · exact nativeSameFFiniteCechTupleODeltaOne_repeatOuter f x v h₀₂ h₀₁
  exfalso
  apply hv
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (h₀₁ h).elim
  · exact (h₀₂ h).elim
  · exact (h₀₁ h.symm).elim
  · rfl
  · exact (h₁₂ h).elim
  · exact (h₀₂ h.symm).elim
  · exact (h₁₂ h.symm).elim
  · rfl

theorem nativeSameFFiniteCechAlternatingDeltaOne_repeat (f : X ⟶ Spec R)
    (x : Slots (NativeSameFFiniteCechOSections X) 1)
    (v : Fin 3 → Fin (nativeSameFFiniteAffineSize X)) (hv : ¬ Function.Injective v) :
    letI : ∀ u, Module R (NativeSameFFiniteCechOSections X u) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    nativeSameFFiniteCechAlternatingTuple
      (delta (nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X)
        (nativeStructureModule X)).asStrict.edges 1 x) v =
      nativeSameFFiniteCechTupleODelta f (fun w => nativeSameFFiniteCechAlternatingTuple x w) v := by
  letI : ∀ u, Module R (NativeSameFFiniteCechOSections X u) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  rw [nativeSameFFiniteCechAlternatingTuple_of_repeat _ v hv]
  exact (nativeSameFFiniteCechTupleODeltaOne_repeat f x v hv).symm

#print axioms nativeSameFFiniteCechTupleODeltaOne_repeat
#print axioms nativeSameFFiniteCechAlternatingDeltaOne_repeat
end HigherReconstruction.D5ActualAffine
end
