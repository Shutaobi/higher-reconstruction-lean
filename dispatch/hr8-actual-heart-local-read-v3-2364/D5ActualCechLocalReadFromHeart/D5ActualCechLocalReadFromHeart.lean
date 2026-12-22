import D5ActualCechOriginalAugmentationAlg
import D5ActualCechZeroOriginalEntry
import HigherReconstruction.D5GeoCompletedChartSectionHom

/-! Realize the original project's LocalRead on the same ordered actual
section atlas. The degree-zero separation and gluing are now proved
rather than supplied. The declared exterior inputs are the
degree-zero heart comparison, absence of negative self-Ext, and the
positive Ext-to-this-exact-Čech comparison for the same pulled T. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
universe u v
variable {Y : Scheme.{u}} {B : Type u} [CommRing B] {m : ℕ}
variable {U : Fin m → Y.Opens} {T : Y.Modules}
variable (P : NativeActualCechLocalizedFaces U T) (a : B →+* chartRing (⊤ : Y.Opens))
variable (cover : (⨆ i, U i) = ⊤)
variable (overlap : ∀ s t : Intersection m 0,
  NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen U s) (nativeActualCechZeroOpen U t))
variable {C : Type v} [Category.{u} C] [Preadditive C] [Linear B C]
variable (embed : Y.Modules ⥤ C) (S : ℤ → C ⥤ C)
variable (heart :
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  End T ≃ₐ[B] End (embed.obj T))
variable (neg : ∀ n : ℤ, n < 0 → Subsingleton (embed.obj T ⟶ (S n).obj (embed.obj T)))
variable (pos :
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
  let ρ := (P.nonemptyRestrictions a).asStrict.edges
  ∀ n : ℕ, (embed.obj T ⟶ (S ((n : ℤ) + 1)).obj (embed.obj T)) ≃
    positive (delta ρ 0) (fun k => delta ρ (k+1)) n)

def actualLocalRead_fromHeart :
    letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
    let ρ := (P.nonemptyRestrictions a).asStrict.edges
    LocalRead (R:=B) (Y:=Slots (NativeActualCechEndSlot U T) 0)
      (N:=fun n => Slots (NativeActualCechEndSlot U T) (n+1))
      S (embed.obj T) (delta ρ 0) (fun k => delta ρ (k+1)) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
  let ρ := (P.nonemptyRestrictions a).asStrict.edges
  let i := nativeActualCechOriginalAugmentation T U a
  have eval :
      (⇑i : End T → Slots (NativeActualCechEndSlot U T) 0) =
        originalEntry (U:=U) (T:=T) :=
    funext fun f => funext fun s => nativeActualCechOriginalAugmentation_reads T U a f s
  have inj : Function.Injective i := eval.symm ▸ P.originalEntry_injective a cover overlap
  have hexact : Function.Exact i (delta ρ 0) := by rw [eval]; exact P.originalEntry_exact a cover overlap
  refine
    { entry := i.comp heart.symm.toAlgHom
      separated := inj.comp heart.symm.injective
      glue := ?_
      negative := neg
      higher := pos }
  intro y
  change delta ρ 0 y = 0 ↔ ∃ f : End (embed.obj T), i (heart.symm f) = y
  constructor
  · intro hy
    obtain ⟨f, hf⟩ := (hexact y).mp hy
    exact ⟨heart f, (congrArg i (heart.symm_apply_apply f)).trans hf⟩
  · rintro ⟨f, hf⟩
    exact (hexact y).mpr ⟨heart.symm f, hf⟩

theorem actualLocalRead_entry_reads_heart
    (heartReads : letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
      ∀ f : End T, heart f = embed.map f)
    (f : End T) (s : Intersection m 0) :
    letI : ∀ u, Algebra B (NativeActualCechEndSlot U T u) := fun u =>
      nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U u) T
    (actualLocalRead_fromHeart P a cover overlap embed S heart neg pos).entry (embed.map f) s =
      evalLinear (nativeActualCechZeroOpen U s) T f := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
  change nativeActualCechOriginalAugmentation T U a (heart.symm (embed.map f)) s = _
  rw [← heartReads f, heart.symm_apply_apply]
  exact nativeActualCechOriginalAugmentation_reads T U a f s

#print axioms actualLocalRead_fromHeart
#print axioms actualLocalRead_entry_reads_heart
end HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
end
