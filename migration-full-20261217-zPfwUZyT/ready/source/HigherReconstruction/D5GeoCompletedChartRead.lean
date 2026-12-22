import HigherReconstruction.D5GeoCompletedChartTwice
import HigherReconstruction.D5GeoCompletedChartQuotient

/-! The readout on the literal t-quotient of each twice-pulled-back
module, not just the iterated tensor product; naturality is with the
same marked restriction maps. -/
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


open Cech
local notation "τ" => Local.time c

def readCut (h : OnCoordinates c N) :
    Time.Mod τ (R ⊗[D] (O ⊗[B] N)) ≃+ Z ⊗[Ambient K] N :=
  (Time.ChartTerm.quotient (timeMap c) (S:=Z) rfl (R ⊗[D] (O ⊗[B] N))).toAddEquiv.trans
    (completedCut c mark h).toAddEquiv

theorem readCut_apply (h : OnCoordinates c N) (x : R ⊗[D] (O ⊗[B] N)) :
    readCut c mark h (Time.reduce τ _ x) =
      completedCut c mark h ((1 : Z) ⊗ₜ[R] x) := rfl

theorem readCut_original (h : OnCoordinates c N) (n : N) :
    readCut c mark h (Time.reduce τ _ ((1 : R) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] n))) =
      (1 : Z) ⊗ₜ[Ambient K] n :=
  completedCut_original c mark h n

theorem readCut_scale (h : OnCoordinates c N) (a : R) (x : Time.Mod τ (R ⊗[D] (O ⊗[B] N))) :
    readCut c mark h (a • x) = overRing c a • readCut c mark h x := by
  obtain ⟨y,rfl⟩ := Time.onto _ _ x
  rw [←map_smul,readCut_apply,readCut_apply,one_tmul_scale,map_smul]
  rfl

theorem readCut_restriction (hN : OnCoordinates c N) (hP : OnCoordinates c P)
    (f : N →ₗ[Ambient K] P) (g : O ⊗[B] N →ₗ[D] O ⊗[B] P)
    (hg : ∀ n : N, g ((1 : O) ⊗ₜ[B] n) = (1 : O) ⊗ₜ[B] (f n))
    (x : Time.Mod τ (R ⊗[D] (O ⊗[B] N))) :
    readCut c mark hP (Time.cut τ (g.baseChange R) x) =
      f.baseChange Z (readCut c mark hN x) := by
  obtain ⟨y,rfl⟩ := Time.onto _ _ x
  rw [Time.cut_apply,readCut_apply,readCut_apply]
  exact completedCut_restriction c mark hN hP f g hg ((1:Z) ⊗ₜ[R] y)

#print axioms readCut
#print axioms readCut_original
#print axioms readCut_scale
#print axioms readCut_restriction
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
