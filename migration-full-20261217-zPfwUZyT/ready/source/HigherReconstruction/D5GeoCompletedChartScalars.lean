import HigherReconstruction.D5GeoCompletedChartFullRead
import HigherReconstruction.D5GeoCompletedChartTarget

/-! Identify the scalar ring on the pulled-back bundle with the
actual two-stage chart. The coordinates coming from the completed base
and those of the original chart are both fixed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open scoped TensorProduct
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 9000
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    {Γ : Type u} [Ring Γ] [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
    [IsScalarTower (Cartan K) (Ambient K) Γ]
    (h : OnFamily (K:=K) Γ)
local notation "B" => Cartan K
local notation "O" => Base K
local notation "D" => Surface c
local notation "R" => Local.BaseRing c
local notation "U" => Ambient K

theorem fullRead_scalar (r : R) (x : Γ) :
    letI := familyAlgebra c mark h
    fullRead c mark h (r ⊗ₜ[D] ((1:O) ⊗ₜ[B] x)) = r ⊗ₜ[U] x := by
  letI := familyAlgebra c mark h
  letI := familyTower c mark h
  exact markedTerm_scalar (Γ:=Γ) (completedSquare c mark) (on_original c mark (familyCoordinates c mark h)) r x

variable (T : Type u) [CommRing T] [Algebra (Cartan K) T] [Algebra (Ambient K) T]
    [IsScalarTower (Cartan K) (Ambient K) T]
    [Algebra (Total K) T] [IsScalarTower (Ambient K) (Total K) T]
local notation "hT" => on_target (K:=K) T

def chartScalars :
    letI := familyAlgebra c mark hT
    R ⊗[D] (O ⊗[B] T) ≃+* (T ⊗[U] R) :=
  (fullRead c mark hT).toRingEquiv.trans (Algebra.TensorProduct.comm U R T).toRingEquiv

theorem chartScalars_tmul (r : R) (a : T) :
    letI := familyAlgebra c mark hT
    chartScalars c mark T (r ⊗ₜ[D] ((1:O) ⊗ₜ[B] a)) = a ⊗ₜ[U] r := by
  letI := familyAlgebra c mark hT
  change Algebra.TensorProduct.comm U R T (fullRead c mark hT (r ⊗ₜ[D] ((1:O) ⊗ₜ[B] a))) = _
  rw [fullRead_scalar,Algebra.TensorProduct.comm_tmul]

#print axioms fullRead_scalar
#print axioms chartScalars_tmul
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
