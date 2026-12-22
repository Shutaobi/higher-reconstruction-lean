import D5GeoOriginalFamilyFreeSplitTwice
import D5GeoCompletedChartOriginalFreeNativeReads

/-! Apply the actual chart comparisons to the same originally given
marked free split. Both End actions, both retractions and the actual
original tensor unit are anchored in the one chart module. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open scoped TensorProduct
universe u
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule

variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    (A V : Type u) [CommRing A] [Algebra (Cartan K) A] [Algebra (Ambient K) A]
    [Algebra (Total K) A] [IsScalarTower (Ambient K) (Total K) A]
    [IsScalarTower (Cartan K) (Ambient K) A]
    [AddCommGroup V] [Module A V]
    [Module (Cartan K) V] [IsScalarTower (Cartan K) A V]
    [Module (Ambient K) V] [IsScalarTower (Ambient K) A V]
    [IsScalarTower (Cartan K) (Ambient K) V]
    [Module.Finite A V] [Module.Projective A V]
    (j : A →ₗ[A] V) (p : V →ₗ[A] A) (e₀ : Module.End A V)
local notation "B" => Cartan K
local notation "O" => Base K
local notation "U" => Ambient K
local notation "D" => Surface c
local notation "R" => Local.BaseRing c
local notation "E" => Module.End A V
local notation "hE" => chart_end_on_target (K:=K) (T:=A) (F:=V)
local notation "hA" => nativeOriginalChartModule_onTarget (K:=K) A A
local notation "hV" => nativeOriginalChartModule_onTarget (K:=K) A V
local notation "jD" => familyRestriction c mark hA hV (j.restrictScalars U)
local notation "pD" => familyRestriction c mark hV hA (p.restrictScalars U)
local notation "eD" => familyRestriction c mark hV hV (e₀.restrictScalars U)
local notation "jR" => (LinearMap.baseChange R jD)
local notation "pR" => (LinearMap.baseChange R pD)
local notation "readR" => (pullSections («B»:=U) R A V ∘ nativeFamilyCompleteModuleRead c mark hV)

theorem nativeOriginalChart_reads_same_markedFreeSplit_twice
    (split : p.comp j = LinearMap.id) (marked : j.comp p = e₀) :
    letI := familyAlgebra c mark hE
    letI := diskModule c mark hA
    letI := diskModule c mark hV
    (pD).comp jD = LinearMap.id ∧ (pR).comp jR = LinearMap.id ∧
    (∀ x : O ⊗[B] V,
      chartEnd («B»:=B) O A V ((1 : O) ⊗ₜ[B] e₀) (pullSections («B»:=B) O A V x) =
        pullSections («B»:=B) O A V (jD (pD x))) ∧
    (∀ x : R ⊗[D] (O ⊗[B] V),
      completedEnd c mark A V (originalSection c (Γ:=E) e₀) (readR x) =
        readR (jR (pR x))) ∧
    (jR ((1 : R) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] (1 : A))) =
      (1 : R) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] j (1 : A))) := by
  letI := familyAlgebra c mark hE
  letI := diskModule c mark hA
  letI := diskModule c mark hV
  have sr : (p.restrictScalars U).comp (j.restrictScalars U) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun split x
  have mr : (j.restrictScalars U).comp (p.restrictScalars U) = e₀.restrictScalars U := by
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun marked x
  obtain ⟨ds, dm⟩ := originalFamily_freeSplit_disk c mark hA hV
    (j.restrictScalars U) (p.restrictScalars U) (e₀.restrictScalars U) sr mr
  obtain ⟨rs, rm⟩ := originalFamily_freeSplit_complete c mark hA hV
    (j.restrictScalars U) (p.restrictScalars U) (e₀.restrictScalars U) sr mr
  refine ⟨ds, rs, ?_, ?_, ?_⟩
  · intro x
    exact (nativeOriginalChart_diskMark_reads_originalAction c mark A V e₀ x).trans
      (congrArg (pullSections («B»:=B) O A V) (LinearMap.congr_fun dm x).symm)
  · intro x
    exact (nativeOriginalChart_completeMark_reads_sameDiskAction c mark A V e₀ x).trans
      (congrArg readR (LinearMap.congr_fun rm x).symm)
  · exact (originalFamily_freeInclusion_reads_twice c mark hA hV (j.restrictScalars U) (1 : A)).2

#print axioms nativeOriginalChart_reads_same_markedFreeSplit_twice

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
