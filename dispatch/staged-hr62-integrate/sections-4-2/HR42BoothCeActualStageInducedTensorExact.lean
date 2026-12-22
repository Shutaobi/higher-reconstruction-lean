import HigherReconstruction.HR42BoothCeActualClosedStageCarrier

/-! The full coordinate stage is exactly the image of its original
k-prefix subspace tensored with R. In contrast to containment of
finitely many generators, this also lifts every allowed coefficient
word in the closed stage through the literal tensor inclusion. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
open scoped TensorProduct BigOperators
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))
    (s : Finset (Sigma I)) (n : ℕ)

abbrev boothActualCeStageInducedPrefix : Submodule k (Term k R (N R X) n) :=
  (Finsupp.supported k k (boothStageCells (boothActualCeStageCells R X B s) n)).comap
    (B n).repr.toLinearMap

def boothActualCeStageInducedTensorMap :
    ↥(boothActualCeStageInducedPrefix R X B s n) ⊗[k] R →ₗ[k] (I n →₀ R) :=
  (boothCePrefixCoordinates R X B n).toLinearMap.comp
    (TensorProduct.map (boothActualCeStageInducedPrefix R X B s n).subtype
      (LinearMap.id : R →ₗ[k] R))

theorem boothActualCeStageInducedTensorMap_tmul_apply
    (x : boothActualCeStageInducedPrefix R X B s n) (a : R) (i : I n) :
    boothActualCeStageInducedTensorMap R X B s n (x ⊗ₜ[k] a) i = (B n).repr x.val i • a := by
  let V := boothActualCeStageInducedPrefix R X B s n
  have e : TensorProduct.map V.subtype (LinearMap.id : R →ₗ[k] R) (x ⊗ₜ[k] a) = x.val ⊗ₜ[k] a :=
    TensorProduct.map_tmul V.subtype (LinearMap.id : R →ₗ[k] R) x a
  change boothCePrefixCoordinates R X B n
    (TensorProduct.map V.subtype (LinearMap.id : R →ₗ[k] R) (x ⊗ₜ[k] a)) i = _
  rw [e]
  change TensorProduct.equivFinsuppOfBasisLeft (B n) (x.val ⊗ₜ[k] a) i = _
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]

def boothActualCeStageInducedBasis (i : I n)
    (hi : i ∈ boothStageCells (boothActualCeStageCells R X B s) n) :
    boothActualCeStageInducedPrefix R X B s n := ⟨B n i, by
  change (((B n).repr (B n i)).support : Set (I n)) ⊆
    boothStageCells (boothActualCeStageCells R X B s) n
  rw [Module.Basis.repr_self]
  intro j hj
  by_cases h : j = i
  · subst j
    exact hi
  · exact ((Finsupp.mem_support_iff.mp hj) (Finsupp.single_eq_of_ne h)).elim⟩

theorem boothActualCeStageInducedTensorMap_basis (i : I n)
    (hi : i ∈ boothStageCells (boothActualCeStageCells R X B s) n) (a : R) :
    boothActualCeStageInducedTensorMap R X B s n
      (boothActualCeStageInducedBasis R X B s n i hi ⊗ₜ[k] a) = Finsupp.single i a := by
  apply Finsupp.ext
  intro j
  rw [boothActualCeStageInducedTensorMap_tmul_apply]
  change (B n).repr (B n i) j • a = Finsupp.single i a j
  rw [Module.Basis.repr_self]
  by_cases h : j = i
  · subst j
    simp only [Finsupp.single_eq_same, one_smul]
  · simp only [Finsupp.single_eq_of_ne h, zero_smul]

theorem boothActualCeStageInducedTensorMap_mem
    (z : ↥(boothActualCeStageInducedPrefix R X B s n) ⊗[k] R) :
    boothActualCeStageInducedTensorMap R X B s n z ∈ boothActualCeStageTerm R X B s n := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul x a =>
    change ((boothActualCeStageInducedTensorMap R X B s n (x ⊗ₜ[k] a)).support : Set (I n)) ⊆
      boothStageCells (boothActualCeStageCells R X B s) n
    intro j hj
    have hx : (((B n).repr x.val).support : Set (I n)) ⊆
        boothStageCells (boothActualCeStageCells R X B s) n := x.property
    apply hx
    apply Finsupp.mem_support_iff.mpr
    intro hz
    have ht : boothActualCeStageInducedTensorMap R X B s n (x ⊗ₜ[k] a) j = 0 := by
      rw [boothActualCeStageInducedTensorMap_tmul_apply, hz, zero_smul]
    exact (Finsupp.mem_support_iff.mp hj) ht

theorem boothActualCeStageInducedTensor_exact (f : I n →₀ R) :
    (∃ z : ↥(boothActualCeStageInducedPrefix R X B s n) ⊗[k] R,
      boothActualCeStageInducedTensorMap R X B s n z = f) ↔
      f ∈ boothActualCeStageTerm R X B s n := by
  constructor
  · rintro ⟨z,rfl⟩
    exact boothActualCeStageInducedTensorMap_mem R X B s n z
  · intro hf
    classical
    let V := boothActualCeStageInducedPrefix R X B s n
    let v (i : I n) : V :=
      if h : i ∈ boothStageCells (boothActualCeStageCells R X B s) n then
        boothActualCeStageInducedBasis R X B s n i h else 0
    let z : ↥V ⊗[k] R := f.sum (fun i a => v i ⊗ₜ[k] a)
    have hf' : (f.support : Set (I n)) ⊆
        boothStageCells (boothActualCeStageCells R X B s) n := hf
    refine ⟨z,?_⟩
    change boothActualCeStageInducedTensorMap R X B s n
      (∑ i ∈ f.support, v i ⊗ₜ[k] f i) = f
    rw [map_sum]
    calc
      _ = ∑ i ∈ f.support, Finsupp.single i (f i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h : i ∈ boothStageCells (boothActualCeStageCells R X B s) n := hf' hi
        have hv : v i = boothActualCeStageInducedBasis R X B s n i h := dif_pos h
        rw [hv]
        exact boothActualCeStageInducedTensorMap_basis R X B s n i h (f i)
      _ = f := Finsupp.sum_single f

theorem boothActualCeStageInducedTensor_range :
    LinearMap.range (boothActualCeStageInducedTensorMap R X B s n) =
      (boothActualCeStageTerm R X B s n).restrictScalars k := by
  ext f
  exact boothActualCeStageInducedTensor_exact R X B s n f

#print axioms boothActualCeStageInducedTensorMap_basis
#print axioms boothActualCeStageInducedTensorMap_mem
#print axioms boothActualCeStageInducedTensor_exact
#print axioms boothActualCeStageInducedTensor_range
end HigherReconstruction.PCTensor.Words
end
