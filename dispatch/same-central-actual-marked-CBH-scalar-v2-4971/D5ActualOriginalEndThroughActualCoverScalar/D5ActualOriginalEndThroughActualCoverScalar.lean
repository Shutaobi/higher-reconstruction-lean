import D5ActualOriginalEndThroughActualCover
import D5ActualStructurePullbackFaceNatural
import D5ActualGlobalEndAlgebraScalar

/-! The global action of original End(U) carries each genuine old
global scalar to the image under the *actual* scheme morphism.
It is not identified through an arbitrary center automorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open NativeActualCechLocalizedFaces
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {T : Y.Modules}

theorem originalGlobalEndRingOnOpen_reads_scalar
    (η : NativeActualRelativeSectionUnit g U T) (W : X.Opens) (base : η.IsActualAffineBaseChange W)
    {L : Y.Opens} (same : g ⁻¹ᵁ W = L) (r : chartRing (⊤ : X.Opens)) :
    η.originalGlobalEndRingOnOpen W base same (nativeActualGlobalEnd_scalarRingHom U r) =
      evalLinear L T (nativeActualGlobalEnd_scalarRingHom T (g.appTop.hom r)) := by
  subst L
  rw [η.originalGlobalEndRingOnOpen_reads]
  apply Eq.symm
  refine η.originalEndOnAffine_unique W base _ _ (fun x => ?_)
  let q := nativeActualOpenRingRestriction (⊤ : X.Opens) W le_top
  let t := nativeActualOpenRingRestriction (⊤ : Y.Opens) (g ⁻¹ᵁ W) le_top
  let y : chartSections (g ⁻¹ᵁ W) T := η.nat.app (op W) x
  let act : chartRing (g ⁻¹ᵁ W) → chartSections (g ⁻¹ᵁ W) T → chartSections (g ⁻¹ᵁ W) T := fun b z => b • z
  have sq : (g.app W).hom (q r) = t (g.appTop.hom r) :=
    nativeActualStructurePullback_face_restriction g ⊤ W le_top le_top r
  change evalLinear (g ⁻¹ᵁ W) T (nativeActualGlobalEnd_scalar T (g.appTop.hom r)) (η.nat.app (op W) x) =
    η.nat.app (op W) (evalLinear W U (nativeActualGlobalEnd_scalar U r) x)
  calc
    _ = act (t (g.appTop.hom r)) y :=
      nativeActualGlobalEnd_scalar_reads T (g.appTop.hom r) (g ⁻¹ᵁ W) (η.nat.app (op W) x)
    _ = act ((g.app W).hom (q r)) y :=
      congrArg (fun c : chartRing (g ⁻¹ᵁ W) => act c y) sq.symm
    _ = η.nat.app (op W) (q r • x) := (η.smul_app W (q r) x).symm
    _ = _ := congrArg (η.nat.app (op W)) (nativeActualGlobalEnd_scalar_reads U r W x).symm

variable {B : Type u} [CommRing B] {m : ℕ} {W : Fin m → X.Opens} {L : Fin m → Y.Opens}

theorem originalEndThroughActualCoverHom_reads_scalar
    (η : NativeActualRelativeSectionUnit g U T)
    (same : ∀ s, g ⁻¹ᵁ nativeAtlasFiniteIntersection W s = nativeAtlasFiniteIntersection L s)
    (base : ∀ s : Finset (Fin m), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection W s))
    (P : NativeActualCechLocalizedFaces L T) (a : B →+* chartRing (⊤ : Y.Opens))
    (cover : (⨆ k, L k) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))
    (r : chartRing (⊤ : X.Opens)) :
    η.originalEndThroughActualCoverHom same base P a cover overlap (nativeActualGlobalEnd_scalarRingHom U r) =
      nativeActualGlobalEnd_scalarRingHom T (g.appTop.hom r) := by
  apply P.originalEntry_injective a cover overlap
  funext s
  exact (η.originalEndThroughActualCoverHom_reads same base P a cover overlap (nativeActualGlobalEnd_scalarRingHom U r) s).trans
    (η.originalGlobalEndRingOnOpen_reads_scalar (nativeAtlasFiniteIntersection W s.val)
      (base s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0))) (same s.val) r)

#print axioms originalGlobalEndRingOnOpen_reads_scalar
#print axioms originalEndThroughActualCoverHom_reads_scalar
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
