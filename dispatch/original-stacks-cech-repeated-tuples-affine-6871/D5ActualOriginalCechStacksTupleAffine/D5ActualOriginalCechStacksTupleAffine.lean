import D5ActualOriginalFiniteFaceSpecPresentation

/-! Stacks 01XD allows tuples with repetitions. The open of any such
tuple is the original native open on its nonempty support, with its
actual old Spec presentation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalCechTupleOpen {n : ℕ} (t : Fin (n + 1) → Fin 6) :
    (literalSixChartScheme K).Opens :=
  Finset.univ.inf ((nativeD5OriginalSixOrderedAtlas K) ∘ t)

theorem nativeD5OriginalCechTupleOpen_support {n : ℕ} (t : Fin (n + 1) → Fin 6) :
    nativeD5OriginalCechTupleOpen K t =
      nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) (Finset.univ.image t) :=
  (Finset.inf_image Finset.univ t (nativeD5OriginalSixOrderedAtlas K)).symm

theorem nativeD5OriginalCechTupleSupport_nonempty {n : ℕ} (t : Fin (n + 1) → Fin 6) :
    (Finset.univ.image t).Nonempty :=
  ⟨t 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

def nativeD5OriginalCechTupleSpecPresentation {n : ℕ} (t : Fin (n + 1) → Fin 6) :
    NativeActualSpecOpenPresentation (nativeD5OriginalCechTupleOpen K t) := by
  rw [nativeD5OriginalCechTupleOpen_support]
  exact nativeD5OriginalFiniteFaceSpecPresentation K _ (nativeD5OriginalCechTupleSupport_nonempty t)

#print axioms nativeD5OriginalCechTupleOpen_support
#print axioms nativeD5OriginalCechTupleSpecPresentation
end HigherReconstruction.D5ActualAffine
end
