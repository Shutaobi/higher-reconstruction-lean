import HigherReconstruction.HR67SameFFiniteCechTopRawEquiv
import HigherReconstruction.HR67SameFCechHOneCoh
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Degree-one homology of the actual top-evaluated R-tuples goes to
the literal original signed cycle quotient. The map on cycles is
the middle same-slot comparison; images of the previous differential
correspond by its actual commuting square. No categorical product
section comparison or derived comparison is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

section Quotient
variable {K A B C A' B' C' : Type u} [CommRing K]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
  [Module K A] [Module K B] [Module K C] [Module K A'] [Module K B'] [Module K C']
  {d : A →ₗ[K] B} {p : B →ₗ[K] C} {d' : A' →ₗ[K] B'} {p' : B' →ₗ[K] C'}

private def nativeSameFCechCycleConjugation (e : B ≃ₗ[K] B') (E : C ≃ₗ[K] C')
    (h : ∀ x, E (p x) = p' (e x)) :
    LinearMap.ker p ≃ₗ[K] LinearMap.ker p' := by
  have H : (LinearMap.ker p).map (e : B →ₗ[K] B') = LinearMap.ker p' := by
    apply Submodule.ext
    intro z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
      apply LinearMap.mem_ker.mpr
      change p' (e y) = 0
      rw [← h y, LinearMap.mem_ker.mp hy, map_zero]
    · intro hz
      obtain ⟨y, rfl⟩ := e.surjective z
      refine Submodule.mem_map.mpr ⟨y, LinearMap.mem_ker.mpr (E.injective ?_), rfl⟩
      rw [h y, LinearMap.mem_ker.mp hz, map_zero]
  exact e.ofSubmodules _ _ H

private def nativeSameFCechCohConjugation
    (a : A ≃ₗ[K] A') (b : B ≃ₗ[K] B') (c : C ≃ₗ[K] C')
    (h0 : ∀ x, b (d x) = d' (a x)) (h1 : ∀ y, c (p y) = p' (b y)) :
    Coh d p ≃ₗ[K] Coh d' p' := by
  let E := nativeSameFCechCycleConjugation b c h1
  let I := (LinearMap.range d).comap (LinearMap.ker p).subtype
  let J := (LinearMap.range d').comap (LinearMap.ker p').subtype
  have he (y : LinearMap.ker p) : (E y : B') = b y.val := rfl
  have H : I.map (E : LinearMap.ker p →ₗ[K] LinearMap.ker p') = J := by
    apply Submodule.ext
    intro z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
      change y.val ∈ LinearMap.range d at hy
      change (E y : B') ∈ LinearMap.range d'
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
      refine LinearMap.mem_range.mpr ⟨a x, ?_⟩
      exact (h0 x).symm.trans ((congrArg (fun v => b v) hx).trans (he y).symm)
    · intro hz
      obtain ⟨y, rfl⟩ := E.surjective z
      change (E y : B') ∈ LinearMap.range d' at hz
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hz
      obtain ⟨w, rfl⟩ := a.surjective x
      refine Submodule.mem_map.mpr ⟨y, ?_, rfl⟩
      change y.val ∈ LinearMap.range d
      exact LinearMap.mem_range.mpr ⟨w, b.injective ((h0 w).trans (hx.trans (he y)))⟩
  exact Submodule.Quotient.equiv I J E H

end Quotient

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} (f : X ⟶ Spec R)

def nativeSameFFiniteCechTopRawCohEquiv :
    letI : ∀ s, Module R (NativeSameFFiniteCechStructureSlotTopSections X s) :=
      nativeSameFFiniteCechStructureSlotTopModule f
    letI : ∀ s, Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    let E := nativeSameFFiniteCechTopRawRestrictions f
    let D := nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    Coh (delta E.asStrict.edges 0) (delta E.asStrict.edges 1) ≃ₗ[R]
      Coh (delta D.asStrict.edges 0) (delta D.asStrict.edges 1) := by
  letI : ∀ s, Module R (NativeSameFFiniteCechStructureSlotTopSections X s) :=
    nativeSameFFiniteCechStructureSlotTopModule f
  letI : ∀ s, Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  exact nativeSameFCechCohConjugation (nativeSameFFiniteCechTopRawEquiv f 0)
    (nativeSameFFiniteCechTopRawEquiv f 1) (nativeSameFFiniteCechTopRawEquiv f 2)
    (nativeSameFFiniteCechTopRawEquiv_delta f 0) (nativeSameFFiniteCechTopRawEquiv_delta f 1)

def nativeSameFFiniteCechTopRawHOneEquiv :
    letI : ∀ s, Module R (NativeSameFFiniteCechStructureSlotTopSections X s) :=
      nativeSameFFiniteCechStructureSlotTopModule f
    letI : ∀ s, Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    let E := nativeSameFFiniteCechTopRawRestrictions f
    let D := nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    Coh (delta E.asStrict.edges 0) (delta E.asStrict.edges 1) ≃ₗ[R]
      (LinearMap.ker (delta D.asStrict.edges 1) ⧸
        LinearMap.range (nativeSameFCechHOneBoundary f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X))) :=
  (nativeSameFFiniteCechTopRawCohEquiv f).trans
    (nativeSameFCechHOneCohEquiv f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)).symm

#print axioms nativeSameFFiniteCechTopRawCohEquiv
#print axioms nativeSameFFiniteCechTopRawHOneEquiv
end HigherReconstruction.D5ActualAffine
end
