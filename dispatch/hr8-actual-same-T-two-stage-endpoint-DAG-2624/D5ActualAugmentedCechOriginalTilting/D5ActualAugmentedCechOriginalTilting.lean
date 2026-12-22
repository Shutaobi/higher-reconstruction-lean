import D5ActualCechOriginalAugmentationAlg
import D5ActualCechZeroOriginalEntry
import D5ActualPositiveCechExactFromTilting

/-! Build the original augmented exact row from sheaf gluing at H⁰
and the comparison of these same ordered positive Cech quotients
with Ext of the image of that same T in its derived category. The
two pullback comparisons are not premises or conclusions here. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
universe u
variable {X : Scheme.{u}} {B : Type u} [CommRing B] {m : ℕ}
variable {U : Fin m → X.Opens} {T : X.Modules}

theorem actualAugmentedCech_of_sameOriginalTilting
    (P : NativeActualCechLocalizedFaces U T) (a : B →+* chartRing (⊤ : X.Opens))
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen U s) (nativeActualCechZeroOpen U t))
    {D : Type*} [Category D] (embed : X.Modules ⥤ D) {S : ℤ → D ⥤ D}
    (original : Tilts S (embed.obj T))
    (extComparison :
      letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
      let r := (P.nonemptyRestrictions a).asStrict.edges
      ∀ n : ℕ, (embed.obj T ⟶ (S ((n : ℤ) + 1)).obj (embed.obj T)) ≃
        positive (delta r 0) (fun k => delta r (k+1)) n) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
    let r := (P.nonemptyRestrictions a).asStrict.edges
    Augmented (nativeActualCechOriginalAugmentation T U a).toLinearMap (delta r 0)
      (fun n => delta r (n+1)) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
  let r := (P.nonemptyRestrictions a).asStrict.edges
  let i := (nativeActualCechOriginalAugmentation T U a).toLinearMap
  have entry (f : End T) : i f = originalEntry (U:=U) (T:=T) f :=
    funext fun s => nativeActualCechOriginalAugmentation_reads T U a f s
  have asFunction : (⇑i : End T → Slots (NativeActualCechEndSlot U T) 0) =
      originalEntry (U:=U) (T:=T) := funext entry
  have inj : Function.Injective i := asFunction.symm ▸ P.originalEntry_injective a cover overlap
  have h₀ : Function.Exact i (delta r 0) := by
    rw [asFunction]
    exact P.originalEntry_exact a cover overlap
  exact actualAugmentedCech_of_original_tilted_positive inj h₀
    (P.actualCech_delta_square a 0) (fun n => P.actualCech_delta_square a (n+1))
    original extComparison

#print axioms actualAugmentedCech_of_sameOriginalTilting
end HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
end
