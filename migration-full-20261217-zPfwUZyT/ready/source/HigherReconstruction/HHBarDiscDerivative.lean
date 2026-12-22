import HigherReconstruction.HHBarDiscPair
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

/-! Actual exterior partial derivatives used at the external legs of
the graphs. We use an integer length so that excessive differentiation
has genuinely zero image rather than a natural-number subtraction at zero. -/

namespace Graph

def layer (k I : Type*) [Field k] [DecidableEq I] (p : ℤ) : Submodule k (Exterior k I) :=
  Submodule.span k {x | ∃ v : List I, (v.length:ℤ) = p ∧ wedge k v = x}

theorem layer_gen (v : List I) : wedge k v ∈ layer k I v.length :=
  Submodule.subset_span ⟨v,rfl,rfl⟩

theorem layer_one : (1:Exterior k I) ∈ layer k I 0 := layer_gen []

theorem layer_mul {x y : Exterior k I} (hx : x ∈ layer k I p) (hy : y ∈ layer k I q) :
    x*y ∈ layer k I (p+q) := by
  refine Submodule.span_induction (p:=fun a _ => a*y ∈ layer k I (p+q))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u,rfl,rfl⟩
    refine Submodule.span_induction (p:=fun b _ => wedge k u*b ∈ layer k I ((u.length:ℤ)+q))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨v,rfl,rfl⟩
      rw [← wedge_append]
      simpa only [List.length_append,Nat.cast_add] using layer_gen (k:=k) (u++v)
    · dsimp only;rw [mul_zero];exact Submodule.zero_mem _
    · intros _ _ _ _ a b;rw [mul_add]; exact Submodule.add_mem _ a b
    · intros r _ _ a;rw [mul_smul_comm];exact Submodule.smul_mem _ r a
  · dsimp only;rw [zero_mul];exact Submodule.zero_mem _
  · intros _ _ _ _ a b;rw [add_mul];exact Submodule.add_mem _ a b
  · intros r _ _ a;rw [smul_mul_assoc];exact Submodule.smul_mem _ r a

theorem layer_exact {x : Exterior k I} (hx : x ∈ layer k I p) :
    x ∈ exactX k I p.toNat := by
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨v,rfl,rfl⟩
  simpa only [Int.toNat_natCast] using in_exact (k:=k) v

theorem negative {x : Exterior k I} (hx : x ∈ layer k I p) (hp : p < 0) :
    x = 0 := by
  have h : layer k I p ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,e,rfl⟩
    omega
  exact h hx

def diff (k : Type*) [Field k] (i : I) : Module.End (Periodic k) (Exterior k I) :=
  CliffordAlgebra.contractLeft (LinearMap.proj i)

theorem diff_one (i : I) : diff k i 1 = 0 := by
  exact CliffordAlgebra.contractLeft_one (0 : QuadraticForm (Periodic k) (I → Periodic k))
    (LinearMap.proj i)

theorem diff_theta (i j : I) : diff k i (theta k j) = if j=i then 1 else 0 := by
  change CliffordAlgebra.contractLeft (LinearMap.proj i)
    (CliffordAlgebra.ι (0 : QuadraticForm (Periodic k) (I → Periodic k)) (Pi.single j 1)) = _
  rw [CliffordAlgebra.contractLeft_ι,LinearMap.proj_apply]
  by_cases e : j=i
  · subst j;rw [Pi.single_eq_same,map_one,if_pos rfl]
  · rw [Pi.single_eq_of_ne (Ne.symm e),map_zero,if_neg e]

theorem diff_mul (i j : I) (x : Exterior k I) :
    diff k i (theta k j * x) = (Pi.single j 1 : I → Periodic k) i • x -
      theta k j * diff k i x := by
  change CliffordAlgebra.contractLeft (LinearMap.proj i)
    (CliffordAlgebra.ι (0 : QuadraticForm (Periodic k) (I → Periodic k)) (Pi.single j 1) * x) = _
  rw [CliffordAlgebra.contractLeft_ι_mul,LinearMap.proj_apply]
  rfl

end Graph

#print axioms Graph.layer_mul
#print axioms Graph.diff_theta
#print axioms Graph.diff_mul
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
