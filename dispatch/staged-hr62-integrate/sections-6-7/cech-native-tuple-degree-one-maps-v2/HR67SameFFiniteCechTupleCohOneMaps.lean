import HigherReconstruction.D5GeoCechPositive
import HigherReconstruction.HR67SameFFiniteCechAlternatingTupleLinear
import HigherReconstruction.HR67SameFFiniteCechTupleDeltaLinear
import HigherReconstruction.HR67SameFFiniteCechTupleDeltaSquareZero
import HigherReconstruction.HR67SameFFiniteCechTupleOrderedChainRead
import HigherReconstruction.HR67SameFFiniteCechAlternatingDeltaZeroFull
import HigherReconstruction.HR67SameFFiniteCechAlternatingDeltaOneFull

/-! The actual ordered and full-tuple degree-one cycle quotients for the
same original cover and the same structure module. The two maps send
cycles and boundaries using the previously fixed degreewise maps. The
ordered quotient is a retract, independently of identifying all full
cycles or comparing with a sheaf-derived functor. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

section CycleQuotient
variable {K A B C A' B' C' : Type u} [CommRing K]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
  [Module K A] [Module K B] [Module K C] [Module K A'] [Module K B'] [Module K C']
  {d₀ : A →ₗ[K] B} {d₁ : B →ₗ[K] C} {e₀ : A' →ₗ[K] B'} {e₁ : B' →ₗ[K] C'}

private def hr67CechOneCyclesMap (m₁ : B →ₗ[K] B') (m₂ : C →ₗ[K] C')
    (h₁ : ∀ z, m₂ (d₁ z) = e₁ (m₁ z)) : LinearMap.ker d₁ →ₗ[K] LinearMap.ker e₁ :=
  (m₁.comp (LinearMap.ker d₁).subtype).codRestrict (LinearMap.ker e₁) (by
    intro z
    apply LinearMap.mem_ker.mpr
    change e₁ (m₁ z.val) = 0
    rw [← h₁ z.val, LinearMap.mem_ker.mp z.property, map_zero])

private def hr67CechOneClassMap (m₀ : A →ₗ[K] A') (m₁ : B →ₗ[K] B') (m₂ : C →ₗ[K] C')
    (h₀ : ∀ x, m₁ (d₀ x) = e₀ (m₀ x)) (h₁ : ∀ z, m₂ (d₁ z) = e₁ (m₁ z)) :
    Coh d₀ d₁ →ₗ[K] Coh e₀ e₁ := by
  let E := hr67CechOneCyclesMap m₁ m₂ h₁
  let P := (LinearMap.range d₀).comap (LinearMap.ker d₁).subtype
  let Q := (LinearMap.range e₀).comap (LinearMap.ker e₁).subtype
  refine P.liftQ (Q.mkQ.comp E) ?_
  intro z hz
  change Q.mkQ (E z) = 0
  refine (Submodule.Quotient.mk_eq_zero Q).mpr ?_
  change (E z).val ∈ LinearMap.range e₀
  change z.val ∈ LinearMap.range d₀ at hz
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hz
  refine LinearMap.mem_range.mpr ⟨m₀ x, ?_⟩
  change e₀ (m₀ x) = m₁ z.val
  exact (h₀ x).symm.trans (congrArg (fun y => m₁ y) hx)

private theorem hr67CechOneClassMap_mk (m₀ : A →ₗ[K] A') (m₁ : B →ₗ[K] B') (m₂ : C →ₗ[K] C')
    (h₀ : ∀ x, m₁ (d₀ x) = e₀ (m₀ x)) (h₁ : ∀ z, m₂ (d₁ z) = e₁ (m₁ z))
    (z : LinearMap.ker d₁) :
    hr67CechOneClassMap m₀ m₁ m₂ h₀ h₁ (Submodule.Quotient.mk z) =
      (Submodule.Quotient.mk (hr67CechOneCyclesMap m₁ m₂ h₁ z) : Coh e₀ e₁) := rfl

private theorem hr67CechOneClassMap_roundtrip
    (m₀ : A →ₗ[K] A') (m₁ : B →ₗ[K] B') (m₂ : C →ₗ[K] C')
    (n₀ : A' →ₗ[K] A) (n₁ : B' →ₗ[K] B) (n₂ : C' →ₗ[K] C)
    (hm₀ : ∀ x, m₁ (d₀ x) = e₀ (m₀ x)) (hm₁ : ∀ z, m₂ (d₁ z) = e₁ (m₁ z))
    (hn₀ : ∀ x, n₁ (e₀ x) = d₀ (n₀ x)) (hn₁ : ∀ z, n₂ (e₁ z) = d₁ (n₁ z))
    (h : ∀ z : LinearMap.ker d₁, n₁ (m₁ z.val) = z.val) (c : Coh d₀ d₁) :
    hr67CechOneClassMap n₀ n₁ n₂ hn₀ hn₁ (hr67CechOneClassMap m₀ m₁ m₂ hm₀ hm₁ c) =
      c := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [hr67CechOneClassMap_mk m₀ m₁ m₂ hm₀ hm₁ z,
    hr67CechOneClassMap_mk n₀ n₁ n₂ hn₀ hn₁ (hr67CechOneCyclesMap m₁ m₂ hm₁ z)]
  have hz : hr67CechOneCyclesMap n₁ n₂ hn₁ (hr67CechOneCyclesMap m₁ m₂ hm₁ z) = z :=
    Subtype.ext (h z)
  exact congrArg (fun w : LinearMap.ker d₁ => (Submodule.Quotient.mk w : Coh d₀ d₁)) hz

end CycleQuotient

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

abbrev nativeSameFFiniteCechOriginalODeltaLinear (f : X ⟶ Spec R) (n : ℕ) :
    letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    Slots (NativeSameFFiniteCechOSections X) n →ₗ[R] Slots (NativeSameFFiniteCechOSections X) (n + 1) :=
  letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  delta (nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X)
    (nativeStructureModule X)).asStrict.edges n

abbrev NativeSameFFiniteCechOrderedCohOne (f : X ⟶ Spec R) : Type u :=
  letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  Coh (nativeSameFFiniteCechOriginalODeltaLinear f 0) (nativeSameFFiniteCechOriginalODeltaLinear f 1)

abbrev NativeSameFFiniteCechTupleCohOne (f : X ⟶ Spec R) : Type u :=
  letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  Coh (nativeSameFFiniteCechTupleODeltaLinear f 0) (nativeSameFFiniteCechTupleODeltaLinear f 1)

theorem nativeSameFFiniteCechTupleODeltaLinear_square01 (f : X ⟶ Spec R) :
    letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    (nativeSameFFiniteCechTupleODeltaLinear f 1).comp (nativeSameFFiniteCechTupleODeltaLinear f 0) =
      0 := by
  letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  apply LinearMap.ext
  intro x
  funext v
  exact nativeSameFFiniteCechTupleODelta_square_zero f x v

private theorem hr67SameFFiniteCechLinearExtend_zero (f : X ⟶ Spec R)
    (x : Slots (NativeSameFFiniteCechOSections X) 0) :
    nativeSameFFiniteCechAlternatingTupleLinear f 1 (nativeSameFFiniteCechOriginalODeltaLinear f 0 x) =
      nativeSameFFiniteCechTupleODeltaLinear f 0 (nativeSameFFiniteCechAlternatingTupleLinear f 0 x) :=
  funext (nativeSameFFiniteCechAlternatingDeltaZero_full f x)

private theorem hr67SameFFiniteCechLinearExtend_one (f : X ⟶ Spec R)
    (x : Slots (NativeSameFFiniteCechOSections X) 1) :
    nativeSameFFiniteCechAlternatingTupleLinear f 2 (nativeSameFFiniteCechOriginalODeltaLinear f 1 x) =
      nativeSameFFiniteCechTupleODeltaLinear f 1 (nativeSameFFiniteCechAlternatingTupleLinear f 1 x) :=
  funext (nativeSameFFiniteCechAlternatingDeltaOne_full f x)

private theorem hr67SameFFiniteCechLinearRead_delta (f : X ⟶ Spec R) (n : ℕ)
    (x : NativeSameFFiniteCechOTupleSlots X n) :
    nativeSameFFiniteCechTupleOrderedReadLinear f (n + 1) (nativeSameFFiniteCechTupleODeltaLinear f n x) =
      nativeSameFFiniteCechOriginalODeltaLinear f n (nativeSameFFiniteCechTupleOrderedReadLinear f n x) :=
  nativeSameFFiniteCechTupleOrderedRead_delta f n x

def nativeSameFFiniteCechCohOneExtend (f : X ⟶ Spec R) :
    letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    NativeSameFFiniteCechOrderedCohOne f →ₗ[R] NativeSameFFiniteCechTupleCohOne f := by
  letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  exact hr67CechOneClassMap
      (nativeSameFFiniteCechAlternatingTupleLinear f 0) (nativeSameFFiniteCechAlternatingTupleLinear f 1)
      (nativeSameFFiniteCechAlternatingTupleLinear f 2)
      (hr67SameFFiniteCechLinearExtend_zero f) (hr67SameFFiniteCechLinearExtend_one f)

def nativeSameFFiniteCechCohOneOrderedRead (f : X ⟶ Spec R) :
    letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    NativeSameFFiniteCechTupleCohOne f →ₗ[R] NativeSameFFiniteCechOrderedCohOne f := by
  letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  exact hr67CechOneClassMap
      (nativeSameFFiniteCechTupleOrderedReadLinear f 0) (nativeSameFFiniteCechTupleOrderedReadLinear f 1)
      (nativeSameFFiniteCechTupleOrderedReadLinear f 2)
      (hr67SameFFiniteCechLinearRead_delta f 0) (hr67SameFFiniteCechLinearRead_delta f 1)

theorem nativeSameFFiniteCechCohOne_orderedRead_extend (f : X ⟶ Spec R)
    (c : NativeSameFFiniteCechOrderedCohOne f) :
    nativeSameFFiniteCechCohOneOrderedRead f (nativeSameFFiniteCechCohOneExtend f c) = c := by
  letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  exact hr67CechOneClassMap_roundtrip
      (nativeSameFFiniteCechAlternatingTupleLinear f 0) (nativeSameFFiniteCechAlternatingTupleLinear f 1)
      (nativeSameFFiniteCechAlternatingTupleLinear f 2)
      (nativeSameFFiniteCechTupleOrderedReadLinear f 0) (nativeSameFFiniteCechTupleOrderedReadLinear f 1)
      (nativeSameFFiniteCechTupleOrderedReadLinear f 2)
      (hr67SameFFiniteCechLinearExtend_zero f) (hr67SameFFiniteCechLinearExtend_one f)
      (hr67SameFFiniteCechLinearRead_delta f 0) (hr67SameFFiniteCechLinearRead_delta f 1)
      (fun z => nativeSameFFiniteCechTupleOrderedRead_alternating z.val) c

#print axioms nativeSameFFiniteCechTupleODeltaLinear_square01
#print axioms nativeSameFFiniteCechCohOneExtend
#print axioms nativeSameFFiniteCechCohOneOrderedRead
#print axioms nativeSameFFiniteCechCohOne_orderedRead_extend
end HigherReconstruction.D5ActualAffine
end
