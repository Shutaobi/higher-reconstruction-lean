import HigherReconstruction.D5GeoCompletedChartSquare

/-! Reduction of a chart pulled first to the marked disk, then to its
actual completed local surface. The target is the same U-module for
all c, with no change of surface coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open Moment.Transfer.GeometryMap.Reduction
open scoped TensorProduct
open TensorProduct
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    {N P : Type u}
    [AddCommGroup N] [Module (Cartan K) N] [Module (Ambient K) N]
    [IsScalarTower (Cartan K) (Ambient K) N]
    [Module (Surface c) (Base K ⊗[Cartan K] N)]
    [IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] N)]
    [AddCommGroup P] [Module (Cartan K) P] [Module (Ambient K) P]
    [IsScalarTower (Cartan K) (Ambient K) P]
    [Module (Surface c) (Base K ⊗[Cartan K] P)]
    [IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] P)]

local notation "B" => Cartan K
local notation "O" => Base K
local notation "D" => Surface c
local notation "R" => Local.BaseRing c
local notation "Z" => centralRing K

def completedCut (h : OnCoordinates c N) :
    Z ⊗[R] (R ⊗[D] (O ⊗[B] N)) ≃ₗ[Z] Z ⊗[Ambient K] N := by
  letI := time_tower c
  exact (centralTerm («B»:=D) («O»:=R) (S:=Z) (O ⊗[B] N)).trans (compare c mark h)

theorem completedCut_original (h : OnCoordinates c N) (n : N) :
    completedCut c mark h ((1 : Z) ⊗ₜ[R] ((1 : R) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] n))) =
      (1 : Z) ⊗ₜ[Ambient K] n := by
  letI := time_tower c
  rw [completedCut,LinearEquiv.trans_apply,read_original]
  exact term_original (centralSquare c mark) (on_original c mark h) n

theorem completedCut_restriction (hN : OnCoordinates c N) (hP : OnCoordinates c P)
    (f : N →ₗ[Ambient K] P) (g : O ⊗[B] N →ₗ[D] O ⊗[B] P)
    (hg : ∀ n : N, g ((1 : O) ⊗ₜ[B] n) = (1 : O) ⊗ₜ[B] (f n))
    (x : Z ⊗[R] (R ⊗[D] (O ⊗[B] N))) :
    completedCut c mark hP ((g.baseChange R).baseChange Z x) =
      f.baseChange Z (completedCut c mark hN x) := by
  letI := time_tower c
  rw [completedCut,completedCut,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    ← read_restriction g x]
  exact term_natural (centralSquare c mark) (on_original c mark hN)
    (on_original c mark hP) f g hg _

#print axioms completedCut
#print axioms completedCut_original
#print axioms completedCut_restriction
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
