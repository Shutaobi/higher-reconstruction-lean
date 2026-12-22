import D5ActualPublishedCompletedMarkedEndCoordinates
import D5ActualPublishedCompletedMarkedComplementScalars
import HigherReconstruction.PeifferStableMap

/-! Once pushforward of End on the same completed bundle is
bijective, the checked coordinates give the literal R_c × M_c
endomorphism equivalence. This keeps the original Γ(p_c) kernel and
the exact free projector, before any deletion quotient. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted
universe u

private theorem nativeSplitCoordinates_comp_bijective
    {R G Z : Type u} [CommRing R] [AddCommGroup G] [Module R G]
    (F : NativeActualFreeSectionSplit R G)
    (f : Z → Module.End R G) (hf : Function.Bijective f) :
    Function.Bijective (fun z => F.endCoordinates (f z)) :=
  F.endCoordinates.bijective.comp hf

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
  (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi))
  (split : j ≫ p = 𝟙 _)

abbrev NativeD5PublishedCompletedActualEndPushBijective
    (T : (publishedIndependentCompleted K c i hi).Modules) : Prop :=
  let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
  letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) :=
    nativeActualGlobalSectionBaseModule a T
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
  Function.Bijective (nativeActualGlobalEndPush a T)

def nativeD5PublishedCompletedMarkedEndEquiv
    (hp : NativeD5PublishedCompletedActualEndPushBijective K c i hi T) :
    let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) :=
      nativeActualGlobalSectionBaseModule a T
    let F := nativeD5PublishedCompletedMarkedSectionSplit K c i hi j p split
    End T ≃ₐ[Local.BaseRing c] Module.End (Local.BaseRing c)
      (Local.BaseRing c × LinearMap.ker F.proj) := by
  let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
  letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) :=
    nativeActualGlobalSectionBaseModule a T
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
  let F := nativeD5PublishedCompletedMarkedSectionSplit K c i hi j p split
  let f : End T → Module.End (Local.BaseRing c) (NativeActualGlobalSections T) :=
    fun z => nativeActualGlobalEndPush a T z
  have hf : Function.Bijective f := hp
  have h : Function.Bijective (nativeD5PublishedCompletedMarkedEndCoordinates K c i hi j p split) :=
    nativeSplitCoordinates_comp_bijective F f hf
  exact AlgEquiv.ofBijective (nativeD5PublishedCompletedMarkedEndCoordinates K c i hi j p split) h

theorem nativeD5PublishedCompletedMarkedEndEquiv_reads
    (hp : NativeD5PublishedCompletedActualEndPushBijective K c i hi T) (x : End T) :
    nativeD5PublishedCompletedMarkedEndEquiv K c i hi j p split hp x =
      nativeD5PublishedCompletedMarkedEndCoordinates K c i hi j p split x := rfl

theorem nativeD5PublishedCompletedMarkedEndEquiv_free
    (hp : NativeD5PublishedCompletedActualEndPushBijective K c i hi T) :
    let M := NativeD5PublishedCompletedMarkedComplement K c i hi j p split
    letI : Module (Local.BaseRing c) M := nativeD5PublishedCompletedComplementModule K c i hi j p split
    nativeD5PublishedCompletedMarkedEndEquiv K c i hi j p split hp (End.of (p ≫ j)) =
      (HigherReconstruction.FiniteQuotient.Standard.C (Local.BaseRing c) M).e := by
  apply LinearMap.ext
  intro x
  change nativeD5PublishedCompletedMarkedEndEquiv K c i hi j p split hp (End.of (p ≫ j)) x = (x.1, 0)
  rw [nativeD5PublishedCompletedMarkedEndEquiv_reads]
  exact nativeD5PublishedCompletedMarkedEndCoordinates_e0 K c i hi j p split (End.of (p ≫ j)) rfl x

#print axioms nativeD5PublishedCompletedMarkedEndEquiv
#print axioms nativeD5PublishedCompletedMarkedEndEquiv_free
end HigherReconstruction.D5ActualAffine
end
