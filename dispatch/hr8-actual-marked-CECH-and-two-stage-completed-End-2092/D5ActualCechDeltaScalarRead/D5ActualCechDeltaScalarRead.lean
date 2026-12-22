import D5ActualCechEndSectionFaces

/-! Reading the true signed Čech maps with scalars restricted from
A to B does not change any value. The A-row can therefore inherit
actual signed exactness from the B-row. No flatness of A over B
is asserted by this lemma. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {U : Fin m → Y.Opens} {T : Y.Modules}

theorem delta_restrictScalar_same_value (P : NativeActualCechLocalizedFaces U T)
    (a : A →+* chartRing (⊤ : Y.Opens)) (n : ℕ) (x : Slots (NativeActualCechEndSlot U T) n) :
    letI : ∀ s, Module A (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule (a.comp (algebraMap B A)) (nativeAtlasFiniteIntersection U s) T
    delta (P.nonemptyRestrictions a).asStrict.edges n x =
      delta (P.nonemptyRestrictions (a.comp (algebraMap B A))).asStrict.edges n x := by
  letI : ∀ s, Module A (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule (a.comp (algebraMap B A)) (nativeAtlasFiniteIntersection U s) T
  funext s
  simp only [delta_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [(P.nonemptyRestrictions a).original_delta_only_nonempty n x s i,
    (P.nonemptyRestrictions (a.comp (algebraMap B A))).original_delta_only_nonempty n x s i]
  rfl

#print axioms delta_restrictScalar_same_value
end HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
end
