import D5ActualCechZeroKernelGluing

/-! The original degree-zero Čech augmentation, proved exact at the
literal ordered section slots once the original unchanged T and
its actual affine-overlap principal localizations are supplied.
This concerns ordinary sheaf End; the derived comparison is separate. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {T : X.Modules}

def NativeOriginalAtlasOverlapData.chartEndFromTop {V : X.Opens}
    (D : NativeOriginalAtlasOverlapData T V V)
    (f : Module.End (chartRing V) (chartSections V T)) :
    {p : AtlasLocalEnd T V // p.on V le_rfl = f} := by
  letI : IsOpenImmersion D.j := D.immersion
  let Sol (W : X.Opens) := ∀ g : Module.End (chartRing W) (chartSections W T),
    {p : AtlasLocalEnd T W // p.on W le_rfl = g}
  have actual : Sol D.j.opensRange := fun g =>
    ⟨(D.locality.basicEndFamily g).asAtlasLocalEnd, D.locality.asAtlasLocalEnd_reads_actualTop g⟩
  have h : D.j.opensRange = V := D.range.trans (inf_idem V)
  have transported : Sol V := h ▸ actual
  exact transported f

namespace NativeActualCechLocalizedFaces
variable {m : ℕ} {U : Fin m → X.Opens} (P : NativeActualCechLocalizedFaces U T)
variable {B : Type u} [CommRing B] (a : B →+* chartRing (⊤ : X.Opens))

def originalEntry (f : T ⟶ T) : Slots (NativeActualCechEndSlot U T) 0 :=
  fun s => evalLinear (nativeActualCechZeroOpen U s) T f

theorem originalEntry_closed :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    ∀ f : T ⟶ T, delta (P.nonemptyRestrictions a).asStrict.edges 0 (originalEntry f) = 0 := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  intro f
  let p (s : Intersection m 0) : AtlasLocalEnd T (nativeActualCechZeroOpen U s) :=
    globalEnd_onOriginalChart (nativeActualCechZeroOpen U s) f
  apply (deltaZero_iff_equalActualFaces (P.nonemptyRestrictions a).asStrict.edges (originalEntry f)).mpr
  intro s i j
  exact (P.zeroFace_reads_atlasLocalEnd a (originalEntry f) p (fun _ => rfl) s i).trans
    (P.zeroFace_reads_atlasLocalEnd a (originalEntry f) p (fun _ => rfl) s j).symm

theorem originalEntry_existsUnique_of_closed
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen U s) (nativeActualCechZeroOpen U t)) :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    ∀ (v : Slots (NativeActualCechEndSlot U T) 0),
    delta (P.nonemptyRestrictions a).asStrict.edges 0 v = 0 →
    ∃! f : T ⟶ T, originalEntry f = v := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  intro v closed
  let p (s : Intersection m 0) : AtlasLocalEnd T (nativeActualCechZeroOpen U s) :=
    ((overlap s s).chartEndFromTop (v s)).val
  have same (s : Intersection m 0) : v s = (p s).on (nativeActualCechZeroOpen U s) le_rfl :=
    ((overlap s s).chartEndFromTop (v s)).property.symm
  obtain ⟨f, read, uniq⟩ :=
    P.deltaZero_existsUnique_globalEnd_of_actualLocalReads a cover overlap v p same closed
  refine ⟨f, funext read, ?_⟩
  intro g hg
  exact uniq g (fun s => congrFun hg s)

theorem originalEntry_exact
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen U s) (nativeActualCechZeroOpen U t)) :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    Function.Exact (originalEntry (U:=U) (T:=T)) (delta (P.nonemptyRestrictions a).asStrict.edges 0) := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  intro v
  constructor
  · intro closed
    exact (P.originalEntry_existsUnique_of_closed a cover overlap v closed).exists
  · rintro ⟨f, rfl⟩
    exact P.originalEntry_closed a f

theorem originalEntry_injective (P₀ : NativeActualCechLocalizedFaces U T)
    (a₀ : B →+* chartRing (⊤ : X.Opens))
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen U s) (nativeActualCechZeroOpen U t)) :
    Function.Injective (originalEntry (U:=U) (T:=T)) := by
  intro f g h
  obtain ⟨_, _, uniq⟩ :=
    P₀.originalEntry_existsUnique_of_closed a₀ cover overlap (originalEntry g)
      (P₀.originalEntry_closed a₀ g)
  exact (uniq f h).trans (uniq g rfl).symm

#print axioms NativeOriginalAtlasOverlapData.chartEndFromTop
#print axioms originalEntry_closed
#print axioms originalEntry_existsUnique_of_closed
#print axioms originalEntry_exact
#print axioms originalEntry_injective
end NativeActualCechLocalizedFaces
end HigherReconstruction.D5ActualAffine
end
