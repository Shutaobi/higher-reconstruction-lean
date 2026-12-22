import HigherReconstruction.HHBarCharHExtClifford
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

/-- Structural induction *at fixed total integer degree* on the exterior
algebra. The coefficient case retains the Laurent weight 2j, and the
letter case lowers the degree by precisely one. -/
theorem induction (T : ℤ → Exterior k I → Prop)
    (base : ∀ m a, Mono m a → T m (algebraMap (Periodic k) (Exterior k I) a))
    (add : ∀ m x y, T m x → T m y → T m (x+y))
    (step : ∀ m i x, T (m-1) x → T m (theta k i * x))
    {x : Exterior k I} (hx : x ∈ piece k I n) : T n x := by
  have h : ∃ z : Exterior k I, reg k I z = reg k I x ∧ T n z := by
    refine generate (fun m y => ∃ z : Exterior k I, reg k I z = y ∧ T m z)
      ?_ ?_ ?_ hx (image_commutes x)
    · intro m a ha
      exact ⟨_,(reg k I).commutes a,base m a ha⟩
    · rintro m u v ⟨y,e,hy⟩ ⟨z,f,hz⟩
      exact ⟨y+z,by rw [map_add,e,f],add m _ _ hy hz⟩
    · rintro m i v ⟨y,e,hy⟩
      exact ⟨theta k i*y,by rw [map_mul,reg_theta,e],step m i y hy⟩
  obtain ⟨z,e,ht⟩ := h
  exact (show z=x from faithful e) ▸ ht

theorem aug_weight {x : Exterior k I} (hx : x ∈ piece k I n) : Mono n (aug x) := by
  refine induction (fun m z => Mono m (aug z)) ?_ ?_ ?_ hx
  · intro m a ha
    rw [AlgHom.commutes,Algebra.algebraMap_self_apply]
    exact ha
  · intro m u v hu hv;rw [map_add];exact hu.add hv
  · intro m i u _
    rw [map_mul,theta,aug_ι,zero_mul]
    exact Mono.zero _

theorem odd_aug {x : Exterior k I} (hx : x ∈ piece k I n) (hn : 2*(n/2)≠n) :
    aug x = 0 := (aug_weight hx).odd_zero hn

theorem aug_constant {x : Exterior k I} (hx : x ∈ piece k I 0) :
    aug x = algebraMap k (Periodic k) (aug x 0) := (aug_weight hx).pack

theorem read_prod (i : I) (x y : Exterior k I) :
    read (Periodic k) i (x*y) = read (Periodic k) i x * y +
    KoszulWick.sign x * read (Periodic k) i y := by
  apply show Function.Injective (represent (Periodic k) I) from faithful
  rw [derivative,map_mul,delta_mul,map_add,map_mul,map_mul,derivative,derivative]
  rw [show represent (Periodic k) I (KoszulWick.sign x) =
      parity (represent (Periodic k) I x) from reg_sign x]

#print axioms induction
#print axioms odd_aug
#print axioms read_prod
end HExt
end HigherReconstruction.Characteristic.K
