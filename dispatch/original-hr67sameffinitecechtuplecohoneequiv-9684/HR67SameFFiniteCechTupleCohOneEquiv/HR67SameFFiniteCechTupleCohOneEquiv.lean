import HigherReconstruction.HR67SameFFiniteCechTupleCohOneMaps
import HigherReconstruction.HR67SameFFiniteCechTupleCocycleReadExtend

/-! Both maps on the actual ordered and full Čech degree-one quotients
are inverse. The full-tuple roundtrip is checked on a representative in
the same kernel of the literal full differential, not on a different
presentation of H¹. No derived comparison is made. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechCohOne_extend_orderedRead (f : X ⟶ Spec R)
    (c : NativeSameFFiniteCechTupleCohOne f) :
    nativeSameFFiniteCechCohOneExtend f (nativeSameFFiniteCechCohOneOrderedRead f c) = c := by
  letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  let d := nativeSameFFiniteCechTupleODeltaLinear f 1
  let P := (LinearMap.range (nativeSameFFiniteCechTupleODeltaLinear f 0)).comap
    (LinearMap.ker d).subtype
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective P c
  let w := nativeSameFFiniteCechAlternatingTupleLinear f 1
    (nativeSameFFiniteCechTupleOrderedReadLinear f 1 z.val)
  have hw : w = z.val := nativeSameFFiniteCechTupleCocycle_extend_read_ker f z
  have hz : w ∈ LinearMap.ker d := by
    rw [hw]
    exact z.property
  let z' : LinearMap.ker d := ⟨w, hz⟩
  have hsame : z' = z := Subtype.ext hw
  change (Submodule.Quotient.mk z' : NativeSameFFiniteCechTupleCohOne f) =
    Submodule.Quotient.mk z
  exact congrArg (fun y : LinearMap.ker d =>
    (Submodule.Quotient.mk y : NativeSameFFiniteCechTupleCohOne f)) hsame

def nativeSameFFiniteCechCohOneEquiv (f : X ⟶ Spec R) :
    letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    NativeSameFFiniteCechOrderedCohOne f ≃ₗ[R] NativeSameFFiniteCechTupleCohOne f := by
  letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  exact
    { nativeSameFFiniteCechCohOneExtend f with
      invFun := nativeSameFFiniteCechCohOneOrderedRead f
      left_inv := nativeSameFFiniteCechCohOne_orderedRead_extend f
      right_inv := nativeSameFFiniteCechCohOne_extend_orderedRead f }

#print axioms nativeSameFFiniteCechCohOne_extend_orderedRead
#print axioms nativeSameFFiniteCechCohOneEquiv
end HigherReconstruction.D5ActualAffine
end
