import HigherReconstruction.D5GeoCompletedChartFullRead
import HigherReconstruction.D5GeoCompletedChartTransport
import HigherReconstruction.D5GeoCompletedChartOriginal

/-! On an original chart Spec T the pullback to the germ is
Spec(T ⊗[U] R). Here the completed degree-zero term is identified
with the endomorphisms of the actual extended projective module.
The original projector acts on each extended vector by applying
the original projector to the vector component. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open scoped TensorProduct
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 440000
set_option maxRecDepth 10000
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    (T F : Type u) [CommRing T] [Algebra (Cartan K) T] [Algebra (Ambient K) T]
    [Algebra (Total K) T] [IsScalarTower (Ambient K) (Total K) T]
    [AddCommGroup F] [Module T F]
    [Module (Cartan K) F] [IsScalarTower (Cartan K) T F]
    [Module (Ambient K) F] [IsScalarTower (Ambient K) T F]
    [IsScalarTower (Cartan K) (Ambient K) F]
    [Module.Finite T F] [Module.Projective T F]
local notation "B" => Cartan K
local notation "O" => Base K
local notation "D" => Surface c
local notation "R" => Local.BaseRing c
local notation "U" => Ambient K
local notation "E" => Module.End T F
local notation "hE" => chart_end_on_target (K:=K) (T:=T) (F:=F)
local notation "A" => (T ⊗[U] R)

def completedEnd :
    letI := familyAlgebra c mark hE
    R ⊗[D] (O ⊗[B] E) ≃+* Module.End A (A ⊗[T] F) :=
  (fullRead c mark hE).toRingEquiv.trans (chartEnd («B»:=U) R T F)

#print axioms completedEnd

theorem completedEnd_original (f : E) (a : A) (x : F) :
    letI := familyAlgebra c mark hE
    completedEnd c mark T F (originalSection c (Γ:=E) f) (a ⊗ₜ[T] x) = a ⊗ₜ[T] (f x) := by
  letI := familyAlgebra c mark hE
  change chartEnd («B»:=U) R T F (fullRead c mark hE
    (originalSection c (Γ:=E) f)) (a ⊗ₜ[T] x) = _
  rw [fullRead_original, chartEnd_original_apply]

#print axioms completedEnd_original

variable (P W : Type u) [CommRing P] [Algebra (Cartan K) P] [Algebra (Ambient K) P]
    [Algebra (Total K) P] [IsScalarTower (Ambient K) (Total K) P]
    [AddCommGroup W] [Module P W]
    [Module (Cartan K) W] [IsScalarTower (Cartan K) P W]
    [Module (Ambient K) W] [IsScalarTower (Ambient K) P W]
    [IsScalarTower (Cartan K) (Ambient K) W]
    [Module.Finite P W] [Module.Projective P W]
local notation "hP" => chart_end_on_target (K:=K) (T:=P) (F:=W)

theorem completedEnd_face (g : F →ₗ[U] W) (ρ : E →ₗ[U] Module.End P W)
    (compat : ∀ f : E, ∀ x : F, g (f x) = ρ f (g x)) :
    letI := familyAlgebra c mark hE
    letI := familyAlgebra c mark hP
    ∀ (x : R ⊗[D] (O ⊗[B] E)) (y : A ⊗[T] F),
      pullRestriction R T P g (completedEnd c mark T F x y) =
        completedEnd c mark P W ((familyRestriction c mark hE hP ρ).baseChange R x)
          (pullRestriction R T P g y) := by
  letI := familyAlgebra c mark hE
  letI := familyAlgebra c mark hP
  intro x y
  change pullRestriction R T P g (chartEnd («B»:=U) R T F (fullRead c mark hE x) y) =
    chartEnd («B»:=U) R P W (fullRead c mark hP
      ((familyRestriction c mark hE hP ρ).baseChange R x)) (pullRestriction R T P g y)
  rw [fullRead_natural]
  exact pullRestriction_action R T P g ρ compat (fullRead c mark hE x) y

#print axioms completedEnd_face
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift

