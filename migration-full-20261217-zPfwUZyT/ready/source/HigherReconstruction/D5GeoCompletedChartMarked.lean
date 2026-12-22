import HigherReconstruction.D5GeoCompletedChartFamilies
import HigherReconstruction.D5GeoCompletedChartExtracted
import HigherReconstruction.D5GeoCompletedChartFlat
import HigherReconstruction.D5GeoCechSquare

/-! Construct all surface actions from the original family equation.
Coherent includes the actual completed augmentation and its common
marked central columns. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open Moment.Transfer.GeometryMap.Reduction
open Cech
open scoped TensorProduct
universe u
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 10000
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    {Γ E : Type u} [Ring Γ] [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
    [IsScalarTower (Cartan K) (Ambient K) Γ]
    [Ring E] [Algebra (Cartan K) E] [Algebra (Ambient K) E]
    [IsScalarTower (Cartan K) (Ambient K) E]
    {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module (Cartan K) (M n)]
    [∀ n, Module (Ambient K) (M n)] [∀ n, IsScalarTower (Cartan K) (Ambient K) (M n)]
    (hΓ : OnFamily (K:=K) Γ) (hE : OnFamily (K:=K) E) (hM : ∀ n, OnFamily (K:=K) (M n))
    (i : Γ →ₐ[Ambient K] E) (d₀ : E →ₗ[Ambient K] M 0)
    (d : ∀ n, M n →ₗ[Ambient K] M (n+1))
local notation "B" => Cartan K
local notation "O" => Base K
local notation "D" => Surface c

def nativeCoherent (v : Option Moment.V → Γ) : Prop :=
  letI := familyAlgebra c mark hΓ
  letI := familyTower c mark hΓ
  letI := familyAlgebra c mark hE
  letI := familyTower c mark hE
  letI : ∀ n, Module D (O ⊗[B] M n) := fun n => diskModule c mark (hM n)
  letI : ∀ n, IsScalarTower O D (O ⊗[B] M n) := fun n => diskTower c mark (hM n)
  coherent (M:=M) c mark (familyCoordinates c mark hΓ) (familyCoordinates c mark hE)
    (fun n => diskCoordinates c mark (hM n)) i d₀ d v

#print axioms nativeCoherent

theorem native_from_original
    (v : Option Moment.V → Γ) (idem : ∀ j, v j * v j = v j)
    (exact : Augmented (i.restrictScalars B).toLinearMap (d₀.restrictScalars B)
      (fun n => (d n).restrictScalars B))
    (bound : Bounded M) (flat : ∀ n, Module.Flat B (M n)) :
    nativeCoherent (M:=M) c mark hΓ hE hM i d₀ d v := by
  letI := familyAlgebra c mark hΓ
  letI := familyTower c mark hΓ
  letI := familyAlgebra c mark hE
  letI := familyTower c mark hE
  letI : ∀ n, Module D (O ⊗[B] M n) := fun n => diskModule c mark (hM n)
  letI : ∀ n, IsScalarTower O D (O ⊗[B] M n) := fun n => diskTower c mark (hM n)
  exact coherent_of_acyclic (M:=M) c mark (familyCoordinates c mark hΓ) (familyCoordinates c mark hE)
    (fun n => diskCoordinates c mark (hM n)) i d₀ d v idem exact bound flat

#print axioms native_from_original
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end

/-! Apply the construction to the original ordered finite affine
cover, its actual alternating face sums, and its original projectors.
The one exactness input is the pre-pullback augmented tilting complex.
The chart inputs are over B and the universal equation, not over c. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open Cech
open scoped TensorProduct
universe u
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 10000
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule

section
variable {K : Type u} [Field K] {m : ℕ}
    {E : Finset (Fin m) → Type u} [∀ s, Ring (E s)] [∀ s, Algebra (Ambient K) (E s)]

theorem on_slots
    (family : ∀ s : Finset (Fin m), s.Nonempty → OnFamily (K:=K) (E s)) (n : ℕ) :
    OnFamily (K:=K) (Slots E n) := by
  intro x
  funext s
  exact family s.val (Finset.card_pos.mp (by rw [s.property]; omega)) (x s)

variable {Γ : Type u} [Ring Γ] [Algebra (Ambient K) Γ]
theorem on_global (read : ∀ s : Intersection m 0, Γ →ₐ[Ambient K] E s.val)
    (family : ∀ s : Finset (Fin m), s.Nonempty → OnFamily (K:=K) (E s))
    (inj : Function.Injective (augmentationAlg E read)) : OnFamily (K:=K) Γ := by
  intro x
  apply inj
  rw [map_smul,map_zero]
  exact on_slots family 0 _

#print axioms on_slots
#print axioms on_global
end

section
variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    {Γ : Type u} [Ring Γ] [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
    [IsScalarTower (Cartan K) (Ambient K) Γ]
    {m : ℕ} {E : Finset (Fin m) → Type u}
    [∀ s, Ring (E s)] [∀ s, Algebra (Cartan K) (E s)] [∀ s, Algebra (Ambient K) (E s)]
    [∀ s, IsScalarTower (Cartan K) (Ambient K) (E s)]
    (read : ∀ s : Intersection m 0, Γ →ₐ[Ambient K] E s.val)
    (ρ : StrictRestrictions (B:=Ambient K) (E:=E))
    (family : ∀ s : Finset (Fin m), s.Nonempty → OnFamily (K:=K) (E s))
    (T F : Finset (Fin m) → Type u) [∀ s, CommRing (T s)] [∀ s, Algebra (Cartan K) (T s)]
    [∀ s, AddCommGroup (F s)] [∀ s, Module (T s) (F s)]
    [∀ s, Module (Cartan K) (F s)] [∀ s, IsScalarTower (Cartan K) (T s) (F s)]
local notation "B" => Cartan K

include T F in
theorem original_cover
    (v : Option Moment.V → Γ) (idem : ∀ j, v j * v j = v j)
    (flat : ∀ s : Finset (Fin m), s.Nonempty → Module.Flat B (T s))
    (fin : ∀ s : Finset (Fin m), s.Nonempty → Module.Finite (T s) (F s))
    (proj : ∀ s : Finset (Fin m), s.Nonempty → Module.Projective (T s) (F s))
    (chart : ∀ s : Finset (Fin m), s.Nonempty → E s ≃ₗ[B] Module.End (T s) (F s))
    (ac : Augmented (M:=fun n => Slots E (n+1))
      ((augmentationAlg E read).restrictScalars B).toLinearMap ((Cech.delta ρ.edges 0).restrictScalars B)
      (fun n => (Cech.delta ρ.edges (n+1)).restrictScalars B)) :
    nativeCoherent (M:=fun n => Slots E (n+1)) c mark (on_global read family ac.inject)
      (on_slots family 0) (fun n => on_slots family (n+1)) (augmentationAlg E read)
      (Cech.delta ρ.edges 0) (fun n => Cech.delta ρ.edges (n+1)) v :=
  native_from_original (M:=fun n => Slots E (n+1)) c mark (on_global read family ac.inject)
    (on_slots family 0) (fun n => on_slots family (n+1)) (augmentationAlg E read)
    (Cech.delta ρ.edges 0) (fun n => Cech.delta ρ.edges (n+1)) v idem ac
    (positive_bounded m E) (positive_end_flat E T F flat fin proj chart)
end

#print axioms original_cover
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
