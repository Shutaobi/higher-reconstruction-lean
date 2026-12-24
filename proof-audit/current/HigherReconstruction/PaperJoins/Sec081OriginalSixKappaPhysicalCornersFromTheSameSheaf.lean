import HigherReconstruction.PaperJoins.Sec081OriginalGlobalSectionsOfNamedImageAndCutArrows
import HigherReconstruction.PaperJoins.Sec081D5OriginalSixPhysicalCornerSmall

/-! Closed physical corners of the *one actual sheaf*. No list of six
splittings, six compatibility assumptions, or six survival assumptions.
The physical residue algebra is End_R(ΓT)/m End_R(ΓT), NOT End(ΓT/mΓT). -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
universe u
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {X : Scheme.{u}} {R : Type u} [CommRing R] [IsLocalRing R]

/-- The actual global-section map followed by mod m, descended from the
given ideal of the original sheaf End. No auxiliary comparison on vertices. -/
def originalSheafEndToKappaResidue81 (a : R →+* chartRing (⊤ : X.Opens)) (T : X.Modules)
    (J : Ideal (CategoryTheory.End T)) [J.IsTwoSided]
    (kills : letI := nativeActualGlobalEndBaseAlgebra a T
      letI := nativeActualGlobalSectionBaseModule a T
      J ≤ RingHom.ker ((physicalEndResidue22 R (NativeActualGlobalSections T)).comp
        (nativeActualGlobalEndPush a T).toRingHom)) :
    letI := nativeActualGlobalSectionBaseModule a T
    ((CategoryTheory.End T) ⧸ J) →+* physicalEndFibre22 R (NativeActualGlobalSections T) := by
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalSectionBaseModule a T
  exact Ideal.Quotient.lift J _ (fun _ hx => kills hx)

/-- Feed the actual sheaf image summands into the original closed-fibre
corner theorem. The labels on the original residue quotient already make
each e nonzero. Faithfulness of the actual Γ action and Nakayama on ΓT
then force each physical residue projector to survive. -/
theorem originalSixKappaCornersOfActualSheaf81
    {K : Type u} [Field K] (a : R →+* chartRing (⊤ : X.Opens)) (T : X.Modules)
    (J : Ideal (CategoryTheory.End T)) [J.IsTwoSided] [Algebra K ((CategoryTheory.End T) ⧸ J)]
    (kills : letI := nativeActualGlobalEndBaseAlgebra a T
      letI := nativeActualGlobalSectionBaseModule a T
      J ≤ RingHom.ker ((physicalEndResidue22 R (NativeActualGlobalSections T)).comp
        (nativeActualGlobalEndPush a T).toRingHom))
    (finite : letI := nativeActualGlobalSectionBaseModule a T
      Module.Finite R (NativeActualGlobalSections T))
    (actual : Function.Bijective (nativeActualGlobalEndPush a T))
    (e : ClosedFibreVertex22 → CategoryTheory.End T) (he : ∀ i, e i * e i = e i)
    (χ : ClosedFibreVertex22 → ((CategoryTheory.End T) ⧸ J) →ₐ[K] K)
    (label : ∀ l i, χ l (Ideal.Quotient.mk J (e i)) = if i = l then 1 else 0)
    (nil : ∀ d : (CategoryTheory.End T) ⧸ J, (∀ l, χ l d = 0) → IsNilpotent d) :
    letI := nativeActualGlobalSectionBaseModule a T
    let M : ClosedFibreVertex22 → Type u := fun i => (NativeActualGlobalSections (image (e i).asHom) : Type u)
    letI : ∀ i, Module R (M i) := fun i => nativeActualGlobalSectionBaseModule a (image (e i).asHom)
    let π := physicalEndResidue22 R (NativeActualGlobalSections T)
    let j := fun i => nativeActualGlobalSectionBaseMap a (image.ι (e i).asHom)
    let s := fun i => nativeActualGlobalSectionBaseMap a (factorThruImage (e i).asHom)
    ∃ c : ClosedFibreVertex22 → physicalEndFibre22 R (NativeActualGlobalSections T) →+* K,
      (∀ i d, c i (originalSheafEndToKappaResidue81 a T J kills d) = χ i d) ∧
      ∀ i, ∃ loc : Module.End R (M i) →+* K,
        (∀ h, loc h = c i (π ((j i).comp (h.comp (s i))))) ∧
        ∀ h, loc h = 0 → ∃ n : ℕ,
          h ^ (n+1) ∈ maximalIdeal R • (⊤ : Submodule R (Module.End R (M i))) := by
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalSectionBaseModule a T
  letI : Module.Finite R (NativeActualGlobalSections T) := finite
  let M : ClosedFibreVertex22 → Type u := fun i => (NativeActualGlobalSections (image (e i).asHom) : Type u)
  letI : ∀ i, Module R (M i) := fun i => nativeActualGlobalSectionBaseModule a (image (e i).asHom)
  let π := physicalEndResidue22 R (NativeActualGlobalSections T)
  let q := originalSheafEndToKappaResidue81 a T J kills
  let push := nativeActualGlobalEndPush a T
  let j := fun i => nativeActualGlobalSectionBaseMap a (image.ι (e i).asHom)
  let s := fun i => nativeActualGlobalSectionBaseMap a (factorThruImage (e i).asHom)
  have split (i : ClosedFibreVertex22) : (s i).comp (j i) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change nativeActualGlobalSectionBaseMap a
      (image.ι (e i).asHom ≫ factorThruImage (e i).asHom) x = x
    rw [originalTautologicalImageSplit81 (e i) (he i)]
    rfl
  have fac (i : ClosedFibreVertex22) : (j i).comp (s i) = push (e i) := by
    apply LinearMap.ext
    intro x
    change nativeActualGlobalSectionBaseMap a
      (factorThruImage (e i).asHom ≫ image.ι (e i).asHom) x = push (e i) x
    rw [image.fac]
    rfl
  have qreads (z : CategoryTheory.End T) : q (Ideal.Quotient.mk J z) = π (push z) := rfl
  have onto : Function.Surjective q := by
    intro y
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, hf⟩ := actual.2 b
    refine ⟨Ideal.Quotient.mk J f, ?_⟩
    exact (qreads f).trans ((congrArg π hf).trans hb)
  have mark (i : ClosedFibreVertex22) : q (Ideal.Quotient.mk J (e i)) = π ((j i).comp (s i)) :=
    (qreads (e i)).trans (congrArg (fun z => π z) (fac i).symm)
  have live (i : ClosedFibreVertex22) : π ((j i).comp (s i)) ≠ 0 := by
    intro hz
    have hmem : push (e i) ∈ physicalEndMax22 R (NativeActualGlobalSections T) :=
      Ideal.Quotient.eq_zero_iff_mem.mp ((congrArg (fun z => π z) (fac i).symm).trans hz)
    change push (e i) ∈ maximalIdeal R • (⊤ : Submodule R (Module.End R (NativeActualGlobalSections T))) at hmem
    have idp : IsIdempotentElem (push (e i)) := (show IsIdempotentElem (e i) from he i).map push
    have hz' := originalCornerIdempotentZero22 (push (e i)) idp 0 (by
      simpa only [Nat.zero_add, pow_one] using hmem)
    have hzero : e i = 0 := actual.1 (hz'.trans (map_zero push).symm)
    have impossible : (0 : K) = 1 := by
      simpa only [hzero, map_zero, if_pos rfl] using label i i
    exact zero_ne_one impossible
  obtain ⟨c, hc, read, hsmall⟩ := originalSixPhysicalCornerSmall22 M j s split χ
    (fun i => Ideal.Quotient.mk J (e i)) label nil q onto mark live
  refine ⟨c, hc, ?_⟩
  intro i
  exact ⟨originalCornerCharacter22 (j i) (s i) (split i) ((c i).comp π) (read i),
    fun _ => rfl, hsmall i⟩

#print axioms originalSheafEndToKappaResidue81
#print axioms originalSixKappaCornersOfActualSheaf81
end HigherReconstruction.D5ActualAffine
end
