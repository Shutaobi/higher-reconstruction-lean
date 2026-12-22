import D5ActualPublishedClosedFibreOldAnchorPrincipalOverlap
import D5ActualPublishedClosedFibreSameOldUSectionTensor
import D5ActualAtlasFiniteIntersectionTFiniteProjective

/-! Produce a finite free retract of the actual rho-base-changed
module on a nonempty original fibre face, from the same old
pointwise finite frame input already used for overlap localization.
No new assumption of frames on the fibre module is made. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedNamedFibre
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixChartActualPrincipalRings
open HROriginalKMCompletedAffineOverIndependentOld
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)

theorem nativeD5OriginalKappaOldFiniteFace_sectionsFiniteProjective
    (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    let I := s.image nativeD5SixChartIndex
    Module.Finite (NativeD5OriginalKappaOldWindowRing K I)
        (NativeD5OriginalKappaOldWindowUSections K U I) ∧
      Module.Projective (NativeD5OriginalKappaOldWindowRing K I)
        (NativeD5OriginalKappaOldWindowUSections K U I) := by
  let X := independentOldRawScheme K
  let C (b : Fin 6) : X.Opens := actualOldKappaChartWindow K (nativeD5SixChartIndex b)
  let Q (W : X.Opens) : Prop :=
    Module.Finite (chartRing W) (chartSections W U) ∧
      Module.Projective (chartRing W) (chartSections W U)
  have hW : nativeAtlasFiniteIntersection C s =
      actualOldKappaFiniteWindow K (s.image nativeD5SixChartIndex) := by
    rw [actualOldKappaFiniteWindow, Finset.inf_image]
    rfl
  obtain ⟨a, ha⟩ := hs
  let A := originalSixChartRing K (nativeD5SixChartIndex a)
  let j : Spec A ⟶ X := originalSixChartIntoIndependentOld K (nativeD5SixChartIndex a)
  letI : IsOpenImmersion j := nativeD5OriginalKappaOldAnchor_open K a
  have same : C a = j.opensRange := nativeD5OriginalKappaOldAnchor_range K a
  let d (b : Fin 6) : A := originalSixPairFstDen K (nativeD5SixChartIndex a) (nativeD5SixChartIndex b)
  have hQ : Q (nativeAtlasFiniteIntersection C s) :=
    nativeActualFiniteIntersection_T_finiteProjective U C s ha j same d
      (fun b _ => nativeD5OriginalKappaOldAnchor_pair_preimage K a b)
      (pt.onSubopen le_top)
  exact (congrArg Q hW).mp hQ

variable (c i : K) (hi : i ^ 2 = -1)
local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "Mχ" => NativeD5OriginalKappaOldWindowUSections K U

theorem nativeD5OriginalKappaSameUFiniteFace_freeSectionRetract
    (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    let I := s.image nativeD5SixChartIndex
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    let N := Bχ I ⊗[Aχ I] Mχ I
    ∃ (n : ℕ) (inc : N →ₗ[Bχ I] (Fin n → Bχ I)) (pr : (Fin n → Bχ I) →ₗ[Bχ I] N),
      pr.comp inc = LinearMap.id := by
  let I := s.image nativeD5SixChartIndex
  let B := Bχ I
  letI : Algebra (Aχ I) B := nativeD5OriginalKappaWindowAlgebra K c i hi I
  let N := B ⊗[Aχ I] Mχ I
  have h := nativeD5OriginalKappaOldFiniteFace_sectionsFiniteProjective K U pt s hs
  have fp : Module.Finite B N ∧ Module.Projective B N :=
    nativeD5OriginalKappaOldUWindowTensor_finiteProjective K c i hi U I h.1 h.2
  letI : Module.Finite B N := fp.1
  letI : Module.Projective B N := fp.2
  obtain ⟨n, v, span⟩ := Module.Finite.exists_fin (R := B) (M := N)
  let q : (Fin n → B) →ₗ[B] N := Fintype.linearCombination B v
  have hq : LinearMap.range q = ⊤ := (Fintype.range_linearCombination B v).trans span
  obtain ⟨j, hj⟩ := q.exists_rightInverse_of_surjective hq
  exact ⟨n, j, q, hj⟩

#print axioms nativeD5OriginalKappaOldFiniteFace_sectionsFiniteProjective
#print axioms nativeD5OriginalKappaSameUFiniteFace_freeSectionRetract
end HigherReconstruction.D5ActualAffine
end
