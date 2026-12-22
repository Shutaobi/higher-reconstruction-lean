import D5ActualPulledOriginalMarkCech
import D5ActualScalarMapOpenEqualityTransport
import D5ActualPointwiseSectionsOnChartPrincipal
import D5ActualMarkedScalarBasisGlueProjection

/-! The local affine pullbacks of the original projection glue to
a genuine global projection on the same target T. Its image
projector is the one already glued as an actual End zero cycle. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {T : Y.Modules}
variable {B : Type u} [CommRing B] {m : ℕ} {W : Fin m → X.Opens} {L : Fin m → Y.Opens}

theorem actualPullbackOldAffineMarkOnOpen_projection
    (W : X.Opens) (η : NativeActualRelativeSectionUnit g U T)
    (base : η.IsActualAffineBaseChange W)
    (j : nativeStructureModule X ⟶ U) (p : U ⟶ nativeStructureModule X)
    {V : Y.Opens} (same : g ⁻¹ᵁ W = V) (x : chartSections V T) :
    (η.pulledUnitInclusion j).val.app (op V)
      (nativeActualScalarMapOpenCongr same (η.pulledProjectionOnAffine W base p) x) =
    actualPullbackOldAffineMarkOnOpen W j p η base same x := by
  subst V
  rfl

theorem actualPulledOriginalMark_has_global_split
    (η : NativeActualRelativeSectionUnit g U T)
    (same : ∀ s, g ⁻¹ᵁ nativeAtlasFiniteIntersection W s = nativeAtlasFiniteIntersection L s)
    (base : ∀ s : Finset (Fin m), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection W s))
    (P : NativeActualCechLocalizedFaces L T) (a : B →+* chartRing (⊤ : Y.Opens))
    (cover : (⨆ k, L k) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))
    {R : Intersection m 0 → CommRingCat.{u}}
    (κ : ∀ s : Intersection m 0, Spec (R s) ⟶ Y) [∀ s, IsOpenImmersion (κ s)]
    (realOpen : ∀ s, nativeActualCechZeroOpen L s = (κ s).opensRange)
    (point : ∀ s, NativeActualTPointwiseSplit T (κ s).opensRange)
    (j : nativeStructureModule X ⟶ U) (p : U ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) :
    ∃ p' : T ⟶ nativeStructureModule Y,
      η.pulledUnitInclusion j ≫ p' = 𝟙 (nativeStructureModule Y) ∧
      p' ≫ η.pulledUnitInclusion j = actualPulledOriginalMark_global η same base j p P a cover overlap := by
  let e' := actualPulledOriginalMark_global η same base j p P a cover overlap
  let j' := η.pulledUnitInclusion j
  let XW (s : Intersection m 0) := nativeActualCechZeroOpen W s
  let YW (s : Intersection m 0) := nativeActualCechZeroOpen L s
  let hs (s : Intersection m 0) : s.val.Nonempty := Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0)
  let q0 (s : Intersection m 0) := η.pulledProjectionOnAffine (XW s) (base s.val (hs s)) p
  let q1 (s : Intersection m 0) := nativeActualScalarMapOpenCongr (same s.val) (q0 s)
  let q (s : Intersection m 0) := nativeActualScalarMapOpenCongr (realOpen s) (q1 s)
  have atlasCover : (⨆ s : Intersection m 0, (κ s).opensRange) = ⊤ :=
    (congrArg iSup (funext fun s => (realOpen s).symm)).trans (nativeActualCechZeroOpen_cover L cover)
  have qOne (s : Intersection m 0) : q s (j'.val.app (op (κ s).opensRange) (1 : chartRing (κ s).opensRange)) = 1 :=
    nativeActualScalarMapOpenCongr_splitOne (realOpen s) j' (q1 s)
      (nativeActualScalarMapOpenCongr_splitOne (same s.val) j' (q0 s)
        (η.pulledProjectionOnAffine_normalizes_original_unit (XW s) (base s.val (hs s)) j p split))
  have qMark (s : Intersection m 0) (x : chartSections (κ s).opensRange T) :
      j'.val.app (op (κ s).opensRange) (q s x) = evalLinear (κ s).opensRange T e' x := by
    refine nativeActualScalarMapOpenCongr_mark (realOpen s) j' e' (q1 s) ?_ x
    apply LinearMap.ext
    intro y
    exact (actualPullbackOldAffineMarkOnOpen_projection (XW s) η (base s.val (hs s)) j p (same s.val) y).trans
      (LinearMap.congr_fun (actualPulledOriginalMark_global_reads η same base j p P a cover overlap s).symm y)
  let data := NativeActualMarkedScalarBasis.fromActualChartProjections κ atlasCover j' e' q qOne qMark
    (nativeActualAtlasBasic_modLocalizes_of_pointwise κ point)
  exact ⟨data.gluedProjection, data.gluedProjection_split, data.gluedProjection_mark⟩

#print axioms actualPullbackOldAffineMarkOnOpen_projection
#print axioms actualPulledOriginalMark_has_global_split
end HigherReconstruction.D5ActualAffine
end
