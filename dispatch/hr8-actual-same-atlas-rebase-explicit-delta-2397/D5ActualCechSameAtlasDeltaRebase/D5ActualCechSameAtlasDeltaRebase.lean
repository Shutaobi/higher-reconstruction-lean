import D5ActualCechEndSectionFaces

/-! Under a change of the scalar ring, each signed Čech differential
on the same actual ordered atlas has the same underlying values.
One checks only the nonempty actual faces, without comparing the
two different types of linear maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {B D : Type u} [CommRing B] [CommRing D]
variable {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}

theorem nativeActualAtlasDelta_same_underlying
    (P : NativeActualCechLocalizedFaces U T)
    (a : B →+* chartRing (⊤ : X.Opens)) (b : D →+* chartRing (⊤ : X.Opens))
    (n : ℕ) (x : Slots (NativeActualCechEndSlot U T) n) :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    letI : ∀ s, Module D (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule b (nativeAtlasFiniteIntersection U s) T
    delta (P.nonemptyRestrictions a).asStrict.edges n x =
      delta (P.nonemptyRestrictions b).asStrict.edges n x := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module D (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule b (nativeAtlasFiniteIntersection U s) T
  let Rₐ := P.nonemptyRestrictions a
  let Rᵦ := P.nonemptyRestrictions b
  change delta Rₐ.asStrict.edges n x = delta Rᵦ.asStrict.edges n x
  funext s
  rw [delta_apply, delta_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hs : (face s i).val.Nonempty := Finset.card_pos.mp (by rw [(face s i).property]; exact Nat.succ_pos n)
  let h := Finset.erase_subset i.val s.val
  have e :
      Rₐ.asStrict.edges s.val i (x (face s i)) =
        Rᵦ.asStrict.edges s.val i (x (face s i)) := by
    calc
      _ = Rₐ.restrict hs h (x (face s i)) := Rₐ.original_delta_only_nonempty n x s i
      _ = Rᵦ.restrict hs h (x (face s i)) := rfl
      _ = _ := (Rᵦ.original_delta_only_nonempty n x s i).symm
  exact congrArg (fun z : NativeActualCechEndSlot U T s.val => sign s.val i.val • z) e

#print axioms nativeActualAtlasDelta_same_underlying
end HigherReconstruction.D5ActualAffine
end
