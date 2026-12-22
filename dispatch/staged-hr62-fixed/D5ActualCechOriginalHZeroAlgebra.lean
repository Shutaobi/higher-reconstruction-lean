import D5ActualCechOriginalAugmentationAlg
import D5ActualCechZeroOriginalEntry
import D5ActualMarkedUnitSplitSheafReadback

/-! The original degree-zero algebra maps isomorphically to the
zero cycles of the genuine ordered Cech End cochains. This part is
ordinary sheaf glueing with its actual multiplication, before any
claim about positive Ext/acyclicity. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {B : Type u} [CommRing B] {m : ℕ}
variable {U : Fin m → X.Opens} {T : X.Modules}

theorem originalHZero_algebra_from_actual_cover
    (P : NativeActualCechLocalizedFaces U T) (a : B →+* chartRing (⊤ : X.Opens))
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen U s) (nativeActualCechZeroOpen U t)) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
    let i := nativeActualCechOriginalAugmentation T U a
    let r := (P.nonemptyRestrictions a).asStrict.edges
    (∀ z, z ∈ i.range ↔ delta r 0 z = 0) ∧
    ∃ e : End T ≃ₐ[B] i.range, ∀ f, (e f : Slots (NativeActualCechEndSlot U T) 0) = i f := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
  let i := nativeActualCechOriginalAugmentation T U a
  let r := (P.nonemptyRestrictions a).asStrict.edges
  have read (f : End T) : i f = originalEntry (U:=U) (T:=T) f :=
    funext fun s => nativeActualCechOriginalAugmentation_reads T U a f s
  have inj : Function.Injective i := by
    intro f g eq
    apply P.originalEntry_injective a cover overlap
    exact (read f).symm.trans (eq.trans (read g))
  refine ⟨?_, ⟨AlgEquiv.ofInjective i inj, fun _ => rfl⟩⟩
  intro z
  change (∃ f, i f = z) ↔ delta r 0 z = 0
  exact (exists_congr (fun f => by rw [read f])).trans ((P.originalEntry_exact a cover overlap) z).symm

theorem originalHZero_entry_reads_same_markedProjector
    (a : B →+* chartRing (⊤ : X.Opens)) (j₀ : nativeStructureModule X ⟶ T)
    (p₀ : T ⟶ nativeStructureModule X) (e₀ : End T) (same : p₀ ≫ j₀ = e₀)
    (s : Intersection m 0) (x : chartSections (nativeActualCechZeroOpen U s) T) :
    (nativeActualCechOriginalAugmentation T U a e₀ s) x =
      j₀.val.app (op (nativeActualCechZeroOpen U s)) (p₀.val.app (op (nativeActualCechZeroOpen U s)) x) := by
  rw [nativeActualCechOriginalAugmentation_reads, ← same]
  rfl

#print axioms originalHZero_algebra_from_actual_cover
#print axioms originalHZero_entry_reads_same_markedProjector
end HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
end
