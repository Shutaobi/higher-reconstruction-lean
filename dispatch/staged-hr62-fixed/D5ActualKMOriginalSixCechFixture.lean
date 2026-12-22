import D5ActualKMOriginalSixPairPrincipal
import D5ActualCechOriginalFacesFromPrincipalAtlas
import D5ActualCechOriginalOverlapFromPrincipalAtlas

/-! Pass the literal six-chart scheme and the actual same T to the
ordered Čech sheaf inputs. Pointwise local frames of that very T
remain the hypothesis. No comparison with a differently chosen
global bundle, no Ext computation, and no completion enter this file. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthCartanFlat
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalActualSixIndex : Fin 6 → Option (Fin 5) := Fin.cases (motive := fun _ => Option (Fin 5)) none some

theorem originalActualSixIndex_onto : Function.Surjective originalActualSixIndex := by
  intro q
  cases q with
  | none => exact ⟨0, rfl⟩
  | some r => exact ⟨r.succ, by simp only [originalActualSixIndex, Fin.cases_succ]⟩

def originalActualSixFinOpens (i : Fin 6) : (literalSixChartScheme K).Opens :=
  originalActualSixChartOpen K (originalActualSixIndex i)

theorem originalActualSixFinOpens_cover : (⨆ i, originalActualSixFinOpens K i) = ⊤ := by
  apply top_unique
  rw [← originalActualSixChartOpen_cover K]
  apply iSup_le
  intro q
  obtain ⟨i, hi⟩ := originalActualSixIndex_onto q
  rw [← hi]
  exact le_iSup (originalActualSixFinOpens K) i

def originalActualSixFinCechFaces
    (T : (literalSixChartScheme K).Modules)
    (pointT : ∀ i, NativeActualTPointwiseSplit T (originalActualSixFinOpens K i)) :
    NativeActualCechLocalizedFaces (originalActualSixFinOpens K) T := by
  letI : ∀ i : Fin 6, IsOpenImmersion (originalActualSixChartJ K (originalActualSixIndex i)) :=
    fun i => originalActualSixChartJ_open K (originalActualSixIndex i)
  exact nativeActualCechLocalizedFaces_of_principalAtlas T (originalActualSixFinOpens K)
    (fun i => originalActualSixChartRing K (originalActualSixIndex i))
    (fun i => originalActualSixChartJ K (originalActualSixIndex i)) (fun _ => rfl)
    (fun i j => originalActualSixPairDenominator K (originalActualSixIndex i) (originalActualSixIndex j))
    (fun i j => originalActualSixPair_principal K (originalActualSixIndex i) (originalActualSixIndex j)) pointT

def originalActualSixFinZeroOverlap
    (T : (literalSixChartScheme K).Modules)
    (pointT : ∀ i, NativeActualTPointwiseSplit T (originalActualSixFinOpens K i))
    (s t : Intersection 6 0) :
    NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen (originalActualSixFinOpens K) s)
      (nativeActualCechZeroOpen (originalActualSixFinOpens K) t) := by
  letI : ∀ i : Fin 6, IsOpenImmersion (originalActualSixChartJ K (originalActualSixIndex i)) :=
    fun i => originalActualSixChartJ_open K (originalActualSixIndex i)
  exact nativeActualCechZeroOverlap_of_principalAtlas T (originalActualSixFinOpens K)
    (fun i => originalActualSixChartRing K (originalActualSixIndex i))
    (fun i => originalActualSixChartJ K (originalActualSixIndex i)) (fun _ => rfl)
    (fun i j => originalActualSixPairDenominator K (originalActualSixIndex i) (originalActualSixIndex j))
    (fun i j => originalActualSixPair_principal K (originalActualSixIndex i) (originalActualSixIndex j)) pointT s t

#print axioms originalActualSixIndex_onto
#print axioms originalActualSixFinOpens_cover
#print axioms originalActualSixFinCechFaces
#print axioms originalActualSixFinZeroOverlap
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthCartanFlat
end
