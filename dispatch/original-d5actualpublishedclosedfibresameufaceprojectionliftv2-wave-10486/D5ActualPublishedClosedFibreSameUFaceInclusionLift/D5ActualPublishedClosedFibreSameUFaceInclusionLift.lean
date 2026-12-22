import D5ActualPublishedClosedFibreSameUSectionProjectorMatrix
import D5ActualPublishedClosedFibreSameUOverlapTensor
import Mathlib.RingTheory.IsTensorProduct

/-! Extend the source split's inclusion to the original smaller fibre
face using its exact same-U overlap tensor equivalence. Its coordinate
read is coefficientwise β on the very same old inclusion. -/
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

def nativeD5OriginalKappaSameUFaceInclusionLift :
    let I := s.image nativeD5SixChartIndex
    let J := t.image nativeD5SixChartIndex
    let l : I ⊆ J := Finset.image_subset_image h
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    let S := Fχ s hs
    {q : (Bχ J ⊗[Aχ J] Mχ J) →ₗ[Bχ J] (Fin S.n → Bχ J) //
      ∀ x : Bχ I ⊗[Aχ I] Mχ I,
        q (nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U x) =
          fun k => nativeD5OriginalKappaFibreWindowRingRestrict K l c i hi (S.inclusion x k)} := by
  let I := s.image nativeD5SixChartIndex
  let J := t.image nativeD5SixChartIndex
  let l : I ⊆ J := Finset.image_subset_image h
  let B := Bχ I
  let D := Bχ J
  let S := Fχ s hs
  let β := nativeD5OriginalKappaFibreWindowRingRestrict K l c i hi
  letI : Algebra (Aχ I) B := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) D := nativeD5OriginalKappaWindowAlgebra K c i hi J
  letI : Algebra B D := β.toAlgebra
  let N := B ⊗[Aχ I] Mχ I
  let M := D ⊗[Aχ J] Mχ J
  let P := Fin S.n → D
  letI : Module B P := Module.compHom P β
  letI : IsScalarTower B D P := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let g : N →ₗ[B] P :=
    { toFun := fun x k => β (S.inclusion x k)
      map_add' := by
        intro x y
        funext k
        change β (S.inclusion (x + y) k) = β (S.inclusion x k) + β (S.inclusion y k)
        rw [S.inclusion.map_add]
        exact β.map_add (S.inclusion x k) (S.inclusion y k)
      map_smul' := by
        intro b x
        funext k
        change β (S.inclusion (b • x) k) = β b * β (S.inclusion x k)
        rw [S.inclusion.map_smul]
        exact β.map_mul b (S.inclusion x k) }
  let data := nativeD5OriginalKappaSameU_overlapTensor_of_oldFrames K c i hi U pt hs h
  let e : (D ⊗[B] N) ≃ₗ[D] M := Classical.choose data
  have he (x : N) : e ((1 : D) ⊗ₜ[B] x) =
      nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U x :=
    Classical.choose_spec data x
  let L : (D ⊗[B] N) →ₗ[D] P :=
    TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton D (N →ₗ[B] P) g)
  have read (x : N) : L ((1 : D) ⊗ₜ[B] x) = g x := by
    change (TensorProduct.AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton D (N →ₗ[B] P) g)) ((1 : D) ⊗ₜ[B] x) = g x
    rw [TensorProduct.AlgebraTensorModule.lift_tmul]
    change (1 : D) • g x = g x
    exact one_smul D (g x)
  refine ⟨L.comp e.symm.toLinearMap, ?_⟩
  intro x
  have hx : e.symm (nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U x) =
      (1 : D) ⊗ₜ[B] x :=
    (congrArg e.symm (he x)).symm.trans (e.symm_apply_apply ((1 : D) ⊗ₜ[B] x))
  change L (e.symm (nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U x)) = g x
  exact (congrArg (fun z : D ⊗[B] N => L z) hx).trans (read x)

#print axioms nativeD5OriginalKappaSameUFaceInclusionLift
end HigherReconstruction.D5ActualAffine
end
