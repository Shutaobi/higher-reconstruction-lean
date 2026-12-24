import HigherReconstruction.PaperJoins.Sec081ActualDualOppositeTransposeRankOne
import HigherReconstruction.PaperJoins.Sec081OriginalSectionsThroughFreeProjector

/-! The actual SAME Γ sheaf map from VdB 3.2.10 and the actual
structural scalar identification Γ(O)=R suffice for the opposite
McKay dictionary, including the exact O-projector. We construct its
functional by evaluation of the physical projection, its free vector by
the physical inclusion, and the opposite end map by actual transpose.
There is no input marking equality or independent McKay algebra
dictionary. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable {Y : Scheme.{u}} {R : Type u} [CommRing R]
variable (a : R →+* chartRing (⊤ : Y.Opens)) {V : Y.Modules}
variable (j : nativeStructureModule Y ⟶ V) (p : V ⟶ nativeStructureModule Y)
variable (split : j ≫ p = 𝟙 _)
local notation "W" => NativeActualGlobalSections V

include split in
theorem originalActualGammaRankOneOfStructuralScalars81
    (scalar : Function.Bijective a) :
    letI := nativeActualGlobalSectionBaseModule a V
    letI := nativeActualGlobalEndBaseAlgebra a V
    ∃ ell : W→ₗ[R]R,
      ell (originalFreeUnitVector81 j)=1 ∧
      nativeActualGlobalEndPush a V (End.of (p≫j)) =
        originalMarkedRankOneOp81 ell (originalFreeUnitVector81 j) := by
  letI := nativeActualGlobalSectionBaseModule a V
  letI := nativeActualGlobalEndBaseAlgebra a V
  let e := RingEquiv.ofBijective a scalar
  let P := (p.val.app (op (⊤ : Y.Opens))).hom
  let ell : W→ₗ[R]R := {
    toFun := fun x => e.symm (P x)
    map_add' := by intro x y; rw [map_add,map_add]
    map_smul' := by
      intro r x
      change e.symm (P (a r • x)) = r • e.symm (P x)
      rw [map_smul]
      let z : chartRing (⊤ : Y.Opens) := P x
      have h : e.symm (a r * z) = r * e.symm z := by
        rw [map_mul,show e.symm (a r)=r from e.symm_apply_apply r]
      exact h }
  have unit : ell (originalFreeUnitVector81 j)=1 := by
    change e.symm (p.val.app (op (⊤ : Y.Opens))
      (j.val.app (op (⊤ : Y.Opens)) (1 : chartRing (⊤ : Y.Opens)))) = 1
    rw [nativeStructureModule_actualSplit_unit V j p split]
    exact map_one _
  refine ⟨ell,unit,?_⟩
  apply LinearMap.ext
  intro x
  have pushRead : nativeActualGlobalEndPush a V (End.of (p≫j)) x =
      nativeActualGlobalSectionBaseMap a j (nativeActualGlobalSectionBaseMap a p x) :=
    nativeActualGlobalEndPush_reads_original_mark a j p (End.of (p≫j)) rfl x
  rw [pushRead]
  let z : chartRing (⊤ : Y.Opens) := P x
  change j.val.app (op (⊤ : Y.Opens)) z =
    a (ell x) • j.val.app (op (⊤ : Y.Opens)) (1 : chartRing (⊤ : Y.Opens))
  have rd : a (ell x) = z := e.apply_symm_apply z
  rw [rd]
  have h := (j.val.app (op (⊤ : Y.Opens))).hom.map_smul
    z (1 : chartRing (⊤ : Y.Opens))
  change j.val.app (op (⊤ : Y.Opens)) (z * 1) =
    z • j.val.app (op (⊤ : Y.Opens)) (1 : chartRing (⊤ : Y.Opens)) at h
  simpa only [mul_one] using h

include split in
theorem originalActualOppositeMarkedDictionaryOfOwnGamma81
    (scalar : Function.Bijective a)
    (reflexive : letI := nativeActualGlobalSectionBaseModule a V; Module.IsReflexive R W)
    (qΓ : Function.Bijective (nativeActualGlobalEndPush a V)) :
    letI := nativeActualGlobalSectionBaseModule a V
    letI := nativeActualGlobalEndBaseAlgebra a V
    let N := Module.Dual R W
    ∃ (l : N→ₗ[R]R) (v : N) (φ : End V ≃ₐ[R](Module.End R N)ᵐᵒᵖ),
      l v=1 ∧ φ (End.of (p≫j))=MulOpposite.op (originalMarkedRankOneOp81 l v) := by
  letI := nativeActualGlobalSectionBaseModule a V
  letI := nativeActualGlobalEndBaseAlgebra a V
  letI := reflexive
  obtain ⟨ell,unit,mark⟩ := originalActualGammaRankOneOfStructuralScalars81 a j p split scalar
  let u := originalFreeUnitVector81 j
  let φ : End V ≃ₐ[R](Module.End R (Module.Dual R W))ᵐᵒᵖ :=
    (AlgEquiv.ofBijective (nativeActualGlobalEndPush a V) qΓ).trans
      originalDualOppositeEndEquiv81
  refine ⟨LinearMap.applyₗ (R:=R) u,ell,φ,unit,?_⟩
  change originalDualOppositeEndEquiv81 (nativeActualGlobalEndPush a V (End.of (p≫j))) = _
  rw [mark]
  exact originalDualOppositeRankOne81 ell u

#print axioms originalActualGammaRankOneOfStructuralScalars81
#print axioms originalActualOppositeMarkedDictionaryOfOwnGamma81
end HigherReconstruction.D5ActualAffine
end
