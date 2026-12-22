import D5ActualPublishedClosedFibreOldSameUOverlapTensor
import D5ActualPublishedClosedFibreSameOldUFaceRestrict
import D5ActualOverlapTensorBaseChange

/-! On the original nonreduced overlap, the actual rho-base-changed
same-U restriction is itself scalar extension. The old overlap
equivalence comes from actual localizations; the two routes into
the new smaller ring are the verified rho square. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedNamedFibre
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)
variable (U : (independentOldRawScheme K).Modules)
local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "Mχ" => NativeD5OriginalKappaOldWindowUSections K U

theorem nativeD5OriginalKappaSameU_overlapTensor_of_oldFrames
    (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
    {s t : Finset (Fin 6)} (hs : s.Nonempty) (h : s ⊆ t) :
    let I := s.image nativeD5SixChartIndex
    let J := t.image nativeD5SixChartIndex
    let l : I ⊆ J := Finset.image_subset_image h
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    letI : Algebra (Bχ I) (Bχ J) :=
      (nativeD5OriginalKappaFibreWindowRingRestrict K l c i hi).toAlgebra
    ∃ e : (Bχ J ⊗[Bχ I] (Bχ I ⊗[Aχ I] Mχ I)) ≃ₗ[Bχ J] (Bχ J ⊗[Aχ J] Mχ J),
      ∀ z : Bχ I ⊗[Aχ I] Mχ I,
        e ((1 : Bχ J) ⊗ₜ[Bχ I] z) = nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U z := by
  let I := s.image nativeD5SixChartIndex
  let J := t.image nativeD5SixChartIndex
  let l : I ⊆ J := Finset.image_subset_image h
  let R := Aχ I
  let S := Aχ J
  let B := Bχ I
  let D := Bχ J
  let M := Mχ I
  let N := Mχ J
  let α : R →+* S := nativeD5OriginalKappaOldWindowRingRestrict K l
  let β : B →+* D := nativeD5OriginalKappaFibreWindowRingRestrict K l c i hi
  letI : Algebra R S := α.toAlgebra
  letI : Algebra R B := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra S D := nativeD5OriginalKappaWindowAlgebra K c i hi J
  letI : Algebra B D := β.toAlgebra
  letI : Algebra R D := (β.comp (algebraMap R B)).toAlgebra
  letI : IsScalarTower R B D := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R S D := IsScalarTower.of_algebraMap_smul (fun a d => by
    change (actualKappaOriginalOldWindowScalar K c i hi J).hom (α a) * d =
      β ((actualKappaOriginalOldWindowScalar K c i hi I).hom a) * d
    exact congrArg (fun y : D => y * d) (nativeD5OriginalKappaWindowRingRestrict_square K l c i hi a))
  obtain ⟨E, hE⟩ := nativeD5OriginalKappaOldFiniteFace_overlapTensor K U pt hs h
  let E₀ : (S ⊗[R] M) ≃ₗ[S] N := E
  let e : (D ⊗[B] (B ⊗[R] M)) ≃ₗ[D] (D ⊗[S] N) :=
    nativeActualOverlapTensorBaseChange E₀
  let r := nativeD5OriginalKappaOldWindowModuleRestrict K l U
  let f := nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U
  have oldRead (x : M) : E₀ ((1 : S) ⊗ₜ[R] x) = r x :=
    (hE 1 x).trans (one_smul S (r x))
  change ∃ e' : (D ⊗[B] (B ⊗[R] M)) ≃ₗ[D] (D ⊗[S] N),
    ∀ z : B ⊗[R] M, e' ((1 : D) ⊗ₜ[B] z) = f z
  refine ⟨e, ?_⟩
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul b x =>
    have hb : b • (1 : D) = β b := by
      change β b * (1 : D) = β b
      exact mul_one (β b)
    calc
      _ = (b • (1 : D)) ⊗ₜ[S] E₀ ((1 : S) ⊗ₜ[R] x) :=
        nativeActualOverlapTensorBaseChange_tmul E₀ 1 b x
      _ = β b ⊗ₜ[S] r x := by rw [hb, oldRead]
      _ = f (b ⊗ₜ[R] x) :=
        (nativeD5OriginalKappaOldUWindowTensorRestrict_tmul K l c i hi U b x).symm

#print axioms nativeD5OriginalKappaSameU_overlapTensor_of_oldFrames
end HigherReconstruction.D5ActualAffine
end
