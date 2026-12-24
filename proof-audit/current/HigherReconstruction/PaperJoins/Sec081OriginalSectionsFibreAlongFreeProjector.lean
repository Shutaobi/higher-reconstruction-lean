import HigherReconstruction.PaperJoins.Sec081OriginalSectionsThroughFreeProjector

/-! On the actual sheaves in the original t-specialization, the endomorphism
cut and the single marked free idempotent determine the module quotient itself.
This never identifies the central surface with the final closed κ-fibre. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
  (a : R →+* chartRing (⊤ : X.Opens)) (b : S →+* chartRing (⊤ : Y.Opens))
  {T : X.Modules} {V : Y.Modules} {f : FibreMap R S}

/-- The *same* semilinear specialization which intertwines every original
endomorphism is onto with kernel exactly tΓT. No chosen map on section
modules, agreement on a presentation of ΓT, or module base-change theorem
is assumed. -/
theorem originalSectionsThroughFreeProjector_quotient81
    (cut : OriginalSheafMarkedTimeCut81 a b T V f)
    (p : T ⟶ nativeStructureModule X) (j : nativeStructureModule X ⟶ T)
    (p' : V ⟶ nativeStructureModule Y) (j' : nativeStructureModule Y ⟶ V)
    (hs : j ≫ p = 𝟙 _) (hs' : j' ≫ p' = 𝟙 _)
    (mark : letI := nativeActualGlobalEndBaseAlgebra a T
            letI := nativeActualGlobalEndBaseAlgebra b V
            cut.red (CategoryTheory.End.of (p ≫ j)) = CategoryTheory.End.of (p' ≫ j')) :
    letI := nativeActualGlobalSectionBaseModule a T
    letI := nativeActualGlobalSectionBaseModule b V
    Function.Surjective (originalSectionsThroughFreeProjector81 a b cut p j') ∧
      ∀ x : NativeActualGlobalSections T,
        originalSectionsThroughFreeProjector81 a b cut p j' x = 0 ↔
          ∃ y : NativeActualGlobalSections T, f.t • y = x := by
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalEndBaseAlgebra b V
  letI := nativeActualGlobalSectionBaseModule a T
  letI := nativeActualGlobalSectionBaseModule b V
  let β := originalSectionsThroughFreeProjector81 a b cut p j'
  let u := originalFreeUnitVector81 j
  let v := originalFreeUnitVector81 j'
  let E : CategoryTheory.End T →ₗ[R] NativeActualGlobalSections T :=
    (LinearMap.applyₗ (R := R) u).comp (nativeActualGlobalEndPush a T).toLinearMap
  let E' : CategoryTheory.End V →ₗ[S] NativeActualGlobalSections V :=
    (LinearMap.applyₗ (R := S) v).comp (nativeActualGlobalEndPush b V).toLinearMap
  have unit : β u = v := calc
    β u = E' (cut.red (nativeActualOriginalGlobalSectionColumn a p u)) := rfl
    _ = E' (cut.red (CategoryTheory.End.of (p ≫ j))) := congrArg (fun z => E' (cut.red z))
      (originalGeometricColumnFree81 a p j)
    _ = E' (CategoryTheory.End.of (p' ≫ j')) := congrArg E' mark
    _ = E' (nativeActualOriginalGlobalSectionColumn b p' v) :=
      congrArg E' (originalGeometricColumnFree81 b p' j').symm
    _ = v := nativeActualOriginalGlobalSectionColumn_reads b p' j' hs' v
  constructor
  · intro y
    obtain ⟨g, hg⟩ := cut.onto (nativeActualOriginalGlobalSectionColumn b p' y)
    refine ⟨E g, ?_⟩
    calc
      β (E g) = nativeActualGlobalEndPush b V (cut.red g) (β u) :=
        originalSectionsThroughFreeProjector_action81 a b cut p j' g u
      _ = E' (cut.red g) := congrArg (fun z => nativeActualGlobalEndPush b V (cut.red g) z) unit
      _ = E' (nativeActualOriginalGlobalSectionColumn b p' y) := congrArg E' hg
      _ = y := nativeActualOriginalGlobalSectionColumn_reads b p' j' hs' y
  · intro x
    constructor
    · intro hx
      let g := nativeActualOriginalGlobalSectionColumn a p x
      have fixed : cut.red g * (CategoryTheory.End.of (p' ≫ j')) = cut.red g := calc
        _ = cut.red g * cut.red (CategoryTheory.End.of (p ≫ j)) := congrArg (fun z : CategoryTheory.End V => cut.red g * z) mark.symm
        _ = cut.red (g * (CategoryTheory.End.of (p ≫ j))) := (map_mul cut.red _ _).symm
        _ = cut.red g := congrArg cut.red (originalGeometricColumnFixed81 a p j hs x)
      have hg : cut.red g = 0 := calc
        _ = cut.red g * (CategoryTheory.End.of (p' ≫ j')) := fixed.symm
        _ = nativeActualOriginalGlobalSectionColumn b p' (E' (cut.red g)) :=
          (originalGeometricColumnEval81 b p' j' (cut.red g)).symm
        _ = nativeActualOriginalGlobalSectionColumn b p' 0 :=
          congrArg (fun z => nativeActualOriginalGlobalSectionColumn b p' z) hx
        _ = 0 := map_zero _
      obtain ⟨w,hw⟩ := (cut.kernel g).mp hg
      refine ⟨E w, ?_⟩
      exact (E.map_smul f.t w).symm.trans ((congrArg E hw).trans
        (nativeActualOriginalGlobalSectionColumn_reads a p j hs x))
    · rintro ⟨y,rfl⟩
      have hg : cut.red (nativeActualOriginalGlobalSectionColumn a p (f.t • y)) = 0 :=
        (congrArg cut.red ((nativeActualOriginalGlobalSectionColumn a p).map_smul f.t y)).trans
          ((cut.kernel _).mpr ⟨nativeActualOriginalGlobalSectionColumn a p y,rfl⟩)
      exact (congrArg E' hg).trans (map_zero E')

#print axioms originalSectionsThroughFreeProjector_quotient81
end HigherReconstruction.D5ActualAffine
end
