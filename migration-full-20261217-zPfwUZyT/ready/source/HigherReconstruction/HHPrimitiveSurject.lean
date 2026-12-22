import HigherReconstruction.HHPrimitiveRealization
import HigherReconstruction.HHPrimitiveTopTest

/-!
# §4: from actual multiplicity equality to a surjective corrected map

A single strict lift is produced by the existing Realization theorem,
which is used here with the actual normalized differential. The simple
Hom tests are turned into surjectivity by the central quotient argument.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarStageRestriction
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.BarConcreteLifting
  HigherReconstruction.HHBarMap HigherReconstruction.HHArityCone
  HigherReconstruction.Spine HigherReconstruction.Spine.Critical
open scoped TensorProduct

universe u v
variable {k R C A B G : Type u} [Field k] [Ring R] [Algebra k R]
  {M : Model k A R} {h : B → ℤ} {q : ℤ} {n : Arrays k B B} {f : Arrays k A B} {u' : B}
  [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) (Top k h q)] [IsScalarTower k (Env k R) (Top k h q)]

namespace StageData
variable (s : StageData M h q n f u') (a₁ : SourceActions M q)
  (a₂ : PulledActions (h := h) (q := q) M n f)
  (c : StrictLifts M.g h q M.u M.m n f u')
  {ι : Type u} [Fintype ι] (F : ι → Type u)
  [∀ i, AddCommGroup (F i)] [∀ i, Module k (F i)] [∀ i, Module (Env k R) (F i)]
  [∀ i, IsScalarTower k (Env k R) (F i)]
  [∀ i, FiniteDimensional k (F i)] [∀ i, IsSimpleModule (Env k R) (F i)]


abbrev SameMultiplicity : Prop :=
  ∀ i, Module.finrank k (Top k h q →ₗ[Env k R] F i) =
    Module.finrank k (Top k M.g q →ₗ[Env k R] F i)

/-- Precisely the surjectivity needed from the critical sequence.
There is no assumption that precomposition is itself onto. -/
abbrev OntoModulo : Prop :=
  ∀ i (y : Top k M.g q →ₗ[Env k R] F i),
    ∃ x : Top k h q →ₗ[Env k R] F i,
      y - x.comp (s.layerMap a₁ a₂ c) ∈
        LinearMap.range (evalCycles (X := F i) a₁ s.minimal s.deep)

variable {F}
  (finite : letI := leftModule k R (Top k h q); Module.Finite R (Top k h q))
  (finite₁ : letI := leftModule k R (Top k M.g q); Module.Finite R (Top k M.g q))
  (dim : SameMultiplicity (M := M) (h := h) (q := q) F)
  (modulo : s.OntoModulo a₁ a₂ c F)

set_option maxHeartbeats 750000 in
omit [Fintype ι] [∀ i, IsSimpleModule (Env k R) (F i)] in
include finite finite₁ dim modulo in
theorem atlas_exists : Nonempty (s.Atlas a₁ a₂ c F) := by
  letI := finite_enveloping (k := k) (R := R) (V := Top k h q) finite
  letI := finite_enveloping (k := k) (R := R) (V := Top k M.g q) finite₁
  refine ⟨fun i => ?_⟩
  letI := finite_Hom_left (k := k) (B := Env k R) (V := Top k h q) (F := F i)
  letI := finite_Hom_left (k := k) (B := Env k R) (V := Top k M.g q) (F := F i)
  exact Classical.choice (charts_exist (k := k)
    (U := Top k h q →ₗ[Env k R] F i) (W := Top k M.g q →ₗ[Env k R] F i)
    (Z := LinearMap.ker (d M (actions k R (F i)) (-q)))
    (LinearMap.lcomp k (F i) (s.layerMap a₁ a₂ c))
    (evalCycles (X := F i) a₁ s.minimal s.deep) (dim i) (modulo i))

variable [CommRing C] [Algebra k C] [Algebra C R] [IsScalarTower k C R]
  [IsNoetherianRing C] [Module.Finite C R] (I : Ideal C)
  [IsAdicComplete I C] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (C ⧸ I)))
  (eig : EigenInput k)
  (distinct : ∀ i j, i ≠ j → ¬ Nonempty (F i ≃ₗ[Env k R] F j))
  (covers : ∀ (T : Type u) [AddCommGroup T] [Module k T] [Module (Env k R) T]
    [IsScalarTower k (Env k R) T] [FiniteDimensional k T] [IsSimpleModule (Env k R) T],
    ∃ i, Nonempty (T ≃ₗ[Env k R] F i))
  {L : Type*} {Ext : L → Type*}
  (cmp : (barDifferential M).SimpleComparison (-q) Ext)
  (bound : ∀ i, Subsingleton (Ext i))

set_option maxHeartbeats 550000 in
include finite finite₁ dim modulo hI residue eig distinct covers cmp bound in
theorem correct_surjective :
    ∃ c' : StrictLifts M.g h q M.u M.m n f u',
      Function.Surjective (s.layerMap a₁ a₂ c') := by
  obtain ⟨χ⟩ := s.atlas_exists a₁ a₂ c finite finite₁ dim modulo
  obtain ⟨m,tk,_,fm,te⟩ := central_data k R C (Top k h q) finite
  letI := finite_residue k C I residue
  let 𝓡 := s.realization a₁ a₂ c χ eig distinct I hI cmp bound
  obtain ⟨y,hy⟩ := 𝓡.all_bijective (fun i => (χ i).block.repair rfl)
  refine ⟨y,onto_of_representatives I hI residue finite _ covers ?_⟩
  intro i x hx
  exact (χ i).separate (LinearMap.lcomp k (F i) (s.layerMap a₁ a₂ y)) (hy i).injective x hx

#print axioms atlas_exists
#print axioms correct_surjective
end StageData
end HigherReconstruction.HHPrimitive

