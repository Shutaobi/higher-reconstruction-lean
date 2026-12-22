import HigherReconstruction.HR42BoothCeActualClosedStage

/-! A single actual closed prefix stage receives any bounded system of
induced subspaces given by finite generators across its degrees. The
map is the original inclusion tensored with id_R, so this describes
the cofinality condition of Booth 6.4.2, not merely realization by a
filtered colimit of individual elements. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))

abbrev boothCePrefixWords := Sigma (fun n : ℕ => Term k R (N R X) n)

def boothCeFinitePrefixSeed (F : Finset (boothCePrefixWords R X)) : Finset (Sigma I) :=
  F.biUnion (fun p => ((B p.1).repr p.2).support.image (Sigma.mk p.1))

def boothActualCePrefixSubspace (s : Finset (Sigma I)) (n : ℕ) :
    Submodule k (Term k R (N R X) n) :=
  (Finsupp.supported k k (boothStageCells (boothActualCeStageCells R X B s) n)).comap
    (B n).repr.toLinearMap

theorem boothCeFinitePrefixSubspace_cofinal (F : Finset (boothCePrefixWords R X))
    (n : ℕ) (V : Submodule k (Term k R (N R X) n))
    (hV : V ≤ Submodule.span k {x : Term k R (N R X) n | (⟨n,x⟩ : boothCePrefixWords R X) ∈ F}) :
    V ≤ boothActualCePrefixSubspace R X B (boothCeFinitePrefixSeed R X B F) n := by
  refine hV.trans (Submodule.span_le.mpr ?_)
  intro x hx
  change (((B n).repr x).support : Set (I n)) ⊆
    boothStageCells (boothActualCeStageCells R X B (boothCeFinitePrefixSeed R X B F)) n
  intro i hi
  have hj : (⟨n,i⟩ : Sigma I) ∈ boothCeFinitePrefixSeed R X B F :=
    Finset.mem_biUnion.mpr ⟨⟨n,x⟩, hx, Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩
  exact boothBarFiniteStage_contains (boothStageDrows R (boothCeCoordinateD R X B))
    (boothCeFinitePrefixSeed R X B F) hj

theorem boothCeFinitePrefixCoordinate_generator (F : Finset (boothCePrefixWords R X))
    (n : ℕ) (x : Term k R (N R X) n)
    (hx : (⟨n,x⟩ : boothCePrefixWords R X) ∈ F) (a : R) :
    boothCePrefixCoordinates R X B n (x ⊗ₜ[k] a) ∈
      boothActualCeStageTerm R X B (boothCeFinitePrefixSeed R X B F) n := by
  change ((boothCePrefixCoordinates R X B n (x ⊗ₜ[k] a)).support : Set (I n)) ⊆
    boothStageCells (boothActualCeStageCells R X B (boothCeFinitePrefixSeed R X B F)) n
  intro i hi
  have hr : (B n).repr x i ≠ 0 := by
    intro hr
    apply (Finsupp.mem_support_iff.mp hi)
    change (TensorProduct.equivFinsuppOfBasisLeft (B n)) (x ⊗ₜ[k] a) i = 0
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, hr, zero_smul]
  have hj : (⟨n,i⟩ : Sigma I) ∈ boothCeFinitePrefixSeed R X B F :=
    Finset.mem_biUnion.mpr ⟨⟨n,x⟩, hx,
      Finset.mem_image.mpr ⟨i,Finsupp.mem_support_iff.mpr hr,rfl⟩⟩
  exact boothBarFiniteStage_contains (boothStageDrows R (boothCeCoordinateD R X B))
    (boothCeFinitePrefixSeed R X B F) hj

theorem boothCeFinitePrefixCoordinate_span (F : Finset (boothCePrefixWords R X))
    (n : ℕ) (x : Term k R (N R X) n)
    (hx : x ∈ Submodule.span k {x : Term k R (N R X) n | (⟨n,x⟩ : boothCePrefixWords R X) ∈ F})
    (a : R) :
    boothCePrefixCoordinates R X B n (x ⊗ₜ[k] a) ∈
      boothActualCeStageTerm R X B (boothCeFinitePrefixSeed R X B F) n := by
  let M := boothActualCeStageTerm R X B (boothCeFinitePrefixSeed R X B F) n
  let ell : Term k R (N R X) n →ₗ[k] (I n →₀ R) :=
    (boothCePrefixCoordinates R X B n).toLinearMap.comp
      ((TensorProduct.mk k (Term k R (N R X) n) R).flip a)
  have hle : Submodule.span k {x : Term k R (N R X) n | (⟨n,x⟩ : boothCePrefixWords R X) ∈ F} ≤
      (M.restrictScalars k).comap ell := by
    apply Submodule.span_le.mpr
    intro y hy
    exact boothCeFinitePrefixCoordinate_generator R X B F n y hy a
  exact hle hx

theorem boothCeFinitePrefixTensor_cofinal (F : Finset (boothCePrefixWords R X))
    (n : ℕ) (V : Submodule k (Term k R (N R X) n))
    (hV : V ≤ Submodule.span k {x : Term k R (N R X) n | (⟨n,x⟩ : boothCePrefixWords R X) ∈ F})
    (z : V ⊗[k] R) :
    boothCePrefixCoordinates R X B n (TensorProduct.map V.subtype (LinearMap.id : R →ₗ[k] R) z) ∈
      boothActualCeStageTerm R X B (boothCeFinitePrefixSeed R X B F) n := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy
  | tmul x a =>
    have hz : TensorProduct.map V.subtype (LinearMap.id : R →ₗ[k] R) (x ⊗ₜ[k] a) =
        x.val ⊗ₜ[k] a :=
      TensorProduct.map_tmul V.subtype (LinearMap.id : R →ₗ[k] R) x a
    rw [hz]
    exact boothCeFinitePrefixCoordinate_span R X B F n x.val (hV x.property) a

#print axioms boothCeFinitePrefixSubspace_cofinal
#print axioms boothCeFinitePrefixCoordinate_generator
#print axioms boothCeFinitePrefixTensor_cofinal
end HigherReconstruction.PCTensor.Words
end
