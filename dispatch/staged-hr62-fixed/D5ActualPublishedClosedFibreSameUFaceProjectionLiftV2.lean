import D5ActualPublishedClosedFibreSameUSectionProjectorMatrix
import D5ActualPublishedClosedFibreSameOldUFaceRestrict
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Extend the source split's projection to the smaller fibre ring
using the actual projected unit vectors restricted from the same U.
The resulting map reads the original transition on every source
free vector after coefficientwise β, not just on generators. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct BigOperators
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedNamedFibre
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable {s t : Finset (Fin 6)} (hs : s.Nonempty) (h : s ⊆ t)
local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "Mχ" => NativeD5OriginalKappaOldWindowUSections K U
local notation "Fχ" => nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt

def nativeD5OriginalKappaSameUFaceProjectionLift :
    let J := t.image nativeD5SixChartIndex
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    (Fin ((Fχ s hs).n) → Bχ J) →ₗ[Bχ J] (Bχ J ⊗[Aχ J] Mχ J) :=
  let I := s.image nativeD5SixChartIndex
  let J := t.image nativeD5SixChartIndex
  let l : I ⊆ J := Finset.image_subset_image h
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
  let S := Fχ s hs
  let r := nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U
  Fintype.linearCombination (Bχ J) (fun k : Fin S.n => r (S.projection (Pi.single k 1)))

theorem nativeD5OriginalKappaSameUFaceProjectionLift_reads
    (x : Fin ((Fχ s hs).n) → Bχ (s.image nativeD5SixChartIndex)) :
    let I := s.image nativeD5SixChartIndex
    let J := t.image nativeD5SixChartIndex
    let l : I ⊆ J := Finset.image_subset_image h
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    nativeD5OriginalKappaSameUFaceProjectionLift K U c i hi pt hs h
        (fun k => nativeD5OriginalKappaFibreWindowRingRestrict K l c i hi (x k)) =
      nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U ((Fχ s hs).projection x) := by
  let I := s.image nativeD5SixChartIndex
  let J := t.image nativeD5SixChartIndex
  let l : I ⊆ J := Finset.image_subset_image h
  let B := Bχ I
  let D := Bχ J
  letI : Algebra (Aχ I) B := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) D := nativeD5OriginalKappaWindowAlgebra K c i hi J
  let S := Fχ s hs
  let β := nativeD5OriginalKappaFibreWindowRingRestrict K l c i hi
  letI : Module B (D ⊗[Aχ J] Mχ J) := Module.compHom (D ⊗[Aχ J] Mχ J) β
  let r : (B ⊗[Aχ I] Mχ I) →ₗ[B] (D ⊗[Aχ J] Mχ J) := nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U
  let b (k : Fin S.n) : Fin S.n → B := Pi.single k 1
  let v (k : Fin S.n) := r (S.projection (b k))
  have coord : (∑ k : Fin S.n, x k • b k) = x := by
    funext j
    simp [b, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  change Fintype.linearCombination D v (fun k => β (x k)) = r (S.projection x)
  calc
    _ = ∑ k : Fin S.n, β (x k) • v k := Fintype.linearCombination_apply _ _ _
    _ = ∑ k : Fin S.n, r (S.projection (x k • b k)) := by
      apply Finset.sum_congr rfl
      intro k _
      have hr : r (x k • S.projection (b k)) = β (x k) • v k :=
        r.map_smul (x k) (S.projection (b k))
      exact hr.symm.trans (congrArg r (S.projection.map_smul (x k) (b k)).symm)
    _ = r (∑ k : Fin S.n, S.projection (x k • b k)) := (map_sum r _ _).symm
    _ = r (S.projection (∑ k : Fin S.n, x k • b k)) :=
      congrArg r (map_sum S.projection _ _).symm
    _ = _ := congrArg (fun z : Fin S.n → B => r (S.projection z)) coord

#print axioms nativeD5OriginalKappaSameUFaceProjectionLift
#print axioms nativeD5OriginalKappaSameUFaceProjectionLift_reads
end HigherReconstruction.D5ActualAffine
end
