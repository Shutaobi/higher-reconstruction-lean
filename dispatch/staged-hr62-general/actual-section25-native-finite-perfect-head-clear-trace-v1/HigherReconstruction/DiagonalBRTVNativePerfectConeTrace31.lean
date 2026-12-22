import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! Finite certificates indexed by the actual composite chain map.
Each step remembers its own literal native perfect-cone predicate; nothing
is asserted about the cone of the composite or about reflection of isomorphisms. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh

open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

/-- A finite itinerary of actual perfect-cone generators, retaining the
raw composite chain arrow in the index. -/
inductive NativePerfectConeTrace31 (R : Type u) [CommRing R] :
    {Y Z : BoundedCoh R} → (Y ⟶ Z) → Prop where
  | nil (Y : BoundedCoh R) : NativePerfectConeTrace31 R (𝟙 Y)
  | cons {Y Z W : BoundedCoh R} (s : Y ⟶ Z) (t : Z ⟶ W)
      (hs : (perfectCone31 R) s) (ht : NativePerfectConeTrace31 R t) :
      NativePerfectConeTrace31 R (s ≫ t)

theorem nativePerfectConeTrace_inverts31 {Y Z : BoundedCoh R} {s : Y ⟶ Z}
    (h : NativePerfectConeTrace31 R s) : IsIso ((qAc R ⋙ qPerf31 R).map s) := by
  induction h with
  | nil Y =>
      rw [CategoryTheory.Functor.map_id (qAc R ⋙ qPerf31 R)]
      infer_instance
  | cons s t hs _ ih =>
      letI : IsIso ((qAc R ⋙ qPerf31 R).map s) := qPerf31_inverts_native s hs
      letI : IsIso ((qAc R ⋙ qPerf31 R).map t) := ih
      rw [CategoryTheory.Functor.map_comp]
      infer_instance

#print axioms NativePerfectConeTrace31
#print axioms nativePerfectConeTrace_inverts31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
