import HigherReconstruction.HHBarCharHyperCoordinates
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

namespace Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open DiagonalPowerBoxes PointRecovery ExteriorCoordinates

theorem exclude (a : I) (i : Leg I) (h : c (P k I) a (basis k I i) ≠ 0) :
    ((basis k I).coord i).comp (fuel k a) = 0 := by
  apply (basis k I).ext
  intro j
  rw [LinearMap.comp_apply,LinearMap.zero_apply]
  rcases eigen k a j with e|e
  · have d : j ≠ i := by
      intro r; subst j
      refine h ?_
      rw [←e]
      change (c (P k I) a * (c (P k I) a * rise k a)) _ = _
      rw [←mul_assoc,(Axis.pair k a).cc,zero_mul]
      rfl
    rw [e,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_of_ne d.symm]
  · rw [e,map_zero]

variable (w : J → I)

theorem supported (x : Vec k w) (j : J) : c (P k I) (w j) (inflate k w x)=0 := by
  generalize h : inflate k w x = z
  rw [← (basis k I).sum_repr z,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul,← h,inflate_repr]
  by_cases g : active k w i
  · rw [g j,smul_zero]
  · rw [show pad k w x i = 0 from dif_neg g,zero_smul]

theorem recovered (z : Space k I) (h : ∀ j, c (P k I) (w j) z=0) :
    inflate k w (read k w z)=z := by
  apply (basis k I).repr.injective
  apply Finsupp.ext
  intro i
  rw [inflate_repr]
  by_cases e : active k w i
  · exact dif_pos e
  obtain ⟨j,hj⟩ := not_forall.mp e
  have q := DFunLike.congr_fun (exclude _ _ hj) z
  rw [LinearMap.comp_apply,fuel_fixes (h j),LinearMap.zero_apply] at q
  rw [show pad k w (read k w z) i = 0 from dif_neg e]
  exact q.symm


namespace Blocks
variable {y w : J → I} (B : Blocks T b y w)

variable [Fintype J]
abbrev p₀ := B.project (fun _ => true)

theorem annihilate (i : J) : c (P k I) (w i) * B.p₀ = 0 := by
  have e := B.kill21 (fun _ => true) i rfl
  rw [e₂₁,smul_mul_assoc,Point.negmul] at e
  have t := congrArg (fun z : ordinary k I => uPow k I 1 • z) e
  dsimp only at t
  rw [smul_smul,u_cancel,one_smul,smul_zero,neg_eq_zero] at t
  exact t

theorem recover (z : Space k I) : inflate k w (read k w (B.p₀ z)) = B.p₀ z :=
  recovered w _ (fun i => DFunLike.congr_fun (B.annihilate i) z)

theorem stable (x : Vec k w) : B.p₀ (inflate k w x) = inflate k w x := by
  classical
  unfold p₀ project
  generalize (Finset.univ : Finset J) = S
  induction S using Finset.induction_on with
  | empty => rw [B.empty]; rfl
  | insert i S hi h =>
    rw [B.cut_insert _ hi,Module.End.mul_apply,h]
    have a : e₂₁ k (w i) (inflate k w x) = 0 := by
      rw [e₂₁,LinearMap.smul_apply,LinearMap.neg_apply,supported,neg_zero,smul_zero]
    have s := DFunLike.congr_fun (complete k (y i) (w i)) (inflate k w x)
    rw [LinearMap.add_apply,e₁₁,Module.End.mul_apply,a,map_zero,zero_add] at s
    exact s

def compress : Space k I →ₗ[Target k I] Vec k w := (read k w).comp B.p₀

theorem split_into (x : Space k I) : inflate k w (B.compress x) = B.p₀ x := B.recover x

theorem split_out (x : Vec k w) : B.compress (inflate k w x) = x := by
  rw [compress,LinearMap.comp_apply,B.stable,read_inflate]

#print axioms recover
#print axioms stable
#print axioms split_into
#print axioms split_out
end Blocks


end Hyper
end Axis
end HigherReconstruction.Characteristic.K
