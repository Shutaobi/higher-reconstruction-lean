import D5ActualPublishedClosedFibreSameUOverlapTensor

/-! The actual same-old-U transition generates the original smaller
fibre face as a module over its own coefficient ring. In particular
a linear map on that face is determined by the literal restrictions
from the larger face, with no extra choice of coordinates. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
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

include pt hs in
theorem nativeD5OriginalKappaSameU_faceRestriction_span :
    let I := s.image nativeD5SixChartIndex
    let J := t.image nativeD5SixChartIndex
    let l : I ⊆ J := Finset.image_subset_image h
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    Submodule.span (Bχ J)
      (Set.range (fun x : Bχ I ⊗[Aχ I] Mχ I =>
        nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U x)) = ⊤ := by
  let I := s.image nativeD5SixChartIndex
  let J := t.image nativeD5SixChartIndex
  let l : I ⊆ J := Finset.image_subset_image h
  let B := Bχ I
  let D := Bχ J
  letI : Algebra (Aχ I) B := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) D := nativeD5OriginalKappaWindowAlgebra K c i hi J
  letI : Algebra B D := (nativeD5OriginalKappaFibreWindowRingRestrict K l c i hi).toAlgebra
  let N := B ⊗[Aχ I] Mχ I
  let P := D ⊗[Aχ J] Mχ J
  let r : N → P := fun x => nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U x
  let S : Submodule D P := Submodule.span D (Set.range r)
  obtain ⟨e, he⟩ := nativeD5OriginalKappaSameU_overlapTensor_of_oldFrames K c i hi U pt hs h
  have mem (x : D ⊗[B] N) : e x ∈ S := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
    | tmul b x =>
      have hb : b ⊗ₜ[B] x = b • ((1 : D) ⊗ₜ[B] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hb, e.map_smul, he]
      exact S.smul_mem b (Submodule.subset_span ⟨x, rfl⟩)
  change S = ⊤
  apply top_unique
  intro y _
  obtain ⟨x, hx⟩ := e.surjective y
  exact hx ▸ mem x

#print axioms nativeD5OriginalKappaSameU_faceRestriction_span
end HigherReconstruction.D5ActualAffine
end
