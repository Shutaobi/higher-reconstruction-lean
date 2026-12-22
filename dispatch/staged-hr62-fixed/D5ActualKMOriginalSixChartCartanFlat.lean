import HROriginalKMSecondSixthGlue
import HROriginalKMSecondCartanBase
import D5ActualKMUniversalSixthBaseFlat

/-! The literal six-chart K–M scheme maps to its original ordered Cartan
base. Each of its charts uses the same coefficient map as the checked
coordinate-flatness theorem. No arc/base completion is inferred. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthCartanFlat
open AlgebraicGeometry CategoryTheory
open W4Universal UniversalResidual
open HROriginalSecondSixthGlue HROriginalKMOriginalCartanBase HROriginalKMSecondCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalActualSixChartRing : Option (Fin 5) → CommRingCat.{u}
  | none => .of (OldUPrincipal K)
  | some r => .of (EAt K r)

def originalActualSixChartJ : (q : Option (Fin 5)) →
    Spec (originalActualSixChartRing K q) ⟶ literalSixChartScheme K
  | none => literalSixChartIncl K none
  | some r => literalSixChartIncl K (some r)

theorem originalActualSixChartJ_open (q : Option (Fin 5)) :
    IsOpenImmersion (originalActualSixChartJ K q) := by
  cases q with
  | none => exact literalSixChartIncl_open K none
  | some r => exact literalSixChartIncl_open K (some r)

def originalActualSixToCartan : literalSixChartScheme K ⟶ Spec (.of (OriginalParameters K)) :=
  literalSixChartToFirst K ≫ firstWireToCartan K

def originalActualSixCartanMap : (q : Option (Fin 5)) →
    CommRingCat.of (OriginalParameters K) ⟶ originalActualSixChartRing K q
  | none => CommRingCat.ofHom (oldUPuBScalar K)
  | some r => CommRingCat.ofHom (originalResidualBScalar K r)

theorem originalActualSixCartan_square (q : Option (Fin 5)) :
    originalActualSixChartJ K q ≫ originalActualSixToCartan K =
      Spec.map (originalActualSixCartanMap K q) := by
  cases q with
  | none =>
    change literalSixChartIncl K none ≫ (literalSixChartToFirst K ≫ firstWireToCartan K) = _
    rw [← Category.assoc, literalSixChartIncl_reads]
    exact originalSixthChart_reads_same_Cartan K
  | some r =>
    change literalSixChartIncl K (some r) ≫ (literalSixChartToFirst K ≫ firstWireToCartan K) = _
    rw [← Category.assoc, literalSixChartIncl_reads]
    exact originalVChart_reads_same_Cartan K r

theorem originalActualSixChartRing_flat (q : Option (Fin 5)) :
    let A := originalActualSixChartRing K q
    letI : Module (OriginalParameters K) A := Module.compHom A (originalActualSixCartanMap K q).hom
    Module.Flat (OriginalParameters K) A := by
  cases q with
  | none => exact oldUPrincipal_flat_actualB K
  | some r => exact actualUniversalResidualChart_flat_originalBase K r

def originalActualSixChartOpen (q : Option (Fin 5)) : (literalSixChartScheme K).Opens :=
  letI := originalActualSixChartJ_open K q
  (originalActualSixChartJ K q).opensRange

theorem originalActualSixChartOpen_cover : (⨆ q, originalActualSixChartOpen K q) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨q, y, hy⟩ := literalSixChartCover K x
  cases q with
  | none =>
    exact (le_iSup (originalActualSixChartOpen K) none) ⟨y, hy⟩
  | some r =>
    exact (le_iSup (originalActualSixChartOpen K) (some r)) ⟨y, hy⟩

#print axioms originalActualSixChartJ_open
#print axioms originalActualSixCartan_square
#print axioms originalActualSixChartRing_flat
#print axioms originalActualSixChartOpen_cover
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthCartanFlat
end
