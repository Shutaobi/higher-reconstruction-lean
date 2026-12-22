import HigherReconstruction.DiagonalOrdinaryOrigin

/-!
# Two independent Laurent periods at the closed point

Reduction of the completed coefficient ring gives k[s±][u±].
The two uncompleted period maps then carry u^q to u^q and (su)^q.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalPoint DiagonalPowerBoxes
open DiagonalResidue
variable {b : I → P k I}
def originL (k I : Type*) [Field k] : S k I →+* Periodic (Periodic k) :=
  AddMonoidAlgebra.mapRangeRingHom ℤ MvPowerSeries.constantCoeff

omit [Fintype I] in
theorem originL_single (q : ℤ) (a : Coeff k I) :
    originL k I (AddMonoidAlgebra.single q a) = AddMonoidAlgebra.single q (constantCoeff a) :=
  AddMonoidAlgebra.mapRangeRingHom_single _ _ _

omit [Fintype I] in
theorem originL_coeff (x : S k I) (q : ℤ) : originL k I x q = constantCoeff (x q) := by
  rw [originL,AddMonoidAlgebra.mapRangeRingHom_apply]

namespace Side
variable (t : Side)

def ratioPulse (k : Type*) [Field k] (t : Side) : Multiplicative ℤ →* Periodic (Periodic k) where
  toFun a := AddMonoidAlgebra.single a.toAdd (AddMonoidAlgebra.single (freq t * a.toAdd) 1)
  map_one' := by
    change AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single (freq t * 0) 1) =
      (1 : Periodic (Periodic k))
    rw [mul_zero]
    rfl
  map_mul' a b := by
    change AddMonoidAlgebra.single (a.toAdd+b.toAdd)
      (AddMonoidAlgebra.single (freq t * (a.toAdd+b.toAdd)) 1) = _
    rw [AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_mul_single,mul_add,mul_one]

def embedPeriod (k : Type*) [Field k] (t : Side) : Periodic k →+* Periodic (Periodic k) :=
  AddMonoidAlgebra.liftNCRingHom
    (AddMonoidAlgebra.singleZeroRingHom.comp AddMonoidAlgebra.singleZeroRingHom)
    (ratioPulse k t) (fun _ _ => mul_comm _ _)

theorem embedPeriod_single (q : ℤ) (a : k) :
    embedPeriod k t (AddMonoidAlgebra.single q a) =
      AddMonoidAlgebra.single q (AddMonoidAlgebra.single (freq t * q) a) := by
  rw [embedPeriod,AddMonoidAlgebra.liftNCRingHom_single]
  change AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single (0 : ℤ) a) *
      AddMonoidAlgebra.single q (AddMonoidAlgebra.single (freq t * q) 1) = _
  rw [AddMonoidAlgebra.single_mul_single,zero_add,AddMonoidAlgebra.single_mul_single,
    zero_add,mul_one]

theorem origin_insert (a : P k I) :
    constantCoeff (t.insert a) = AddMonoidAlgebra.single 0 (constantCoeff a) := by
  let c := constantCoeff a
  have h : constantCoeff (a - MvPowerSeries.C c) = 0 := by
    rw [map_sub,constantCoeff_C]
    exact sub_self c
  have he : constantCoeff (t.insert (a - MvPowerSeries.C c)) = 0 := by
    rw [insert_apply]
    apply const_subst _ (fun i => by cases t <;> exact constantCoeff_X _)
    rw [embedPotential,← coeff_zero_eq_constantCoeff,coeff_map,
      coeff_zero_eq_constantCoeff,h,map_zero]
  have h' : t.insert (MvPowerSeries.C c : P k I) =
      MvPowerSeries.C ((algebraMap k (Periodic k)) c) := by
    rw [insert_apply,embedPotential,map_C,← substAlgHom_apply (good t)]
    exact (substAlgHom (good t)).commutes _
  rw [map_sub,h',map_sub,constantCoeff_C,sub_eq_zero] at he
  exact he

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 94000 in
theorem origin_push (a : Target k I) : originL k I (liftCoeffs t a) =
    embedPeriod k t (origin k I a) := by
  induction a using Finsupp.induction_linear with
  | zero => rw [(liftCoeffs t).map_zero,(originL k I).map_zero,(origin k I).map_zero,(embedPeriod k t).map_zero]
  | add a b ha hb => rw [(liftCoeffs t).map_add,(originL k I).map_add,(origin k I).map_add,
      (embedPeriod k t).map_add,ha,hb]
  | single q a =>
    change originL k I (liftCoeffs t (AddMonoidAlgebra.single q a)) =
      embedPeriod k t (origin k I (AddMonoidAlgebra.single q a))
    rw [lift_single,originL_single,origin_single,embedPeriod_single,map_mul,origin_insert,
      factor,constantCoeff_C,AddMonoidAlgebra.single_mul_single,zero_add,mul_one]

theorem independent (q r : ℤ) (a b : k) :
    embedPeriod k first (AddMonoidAlgebra.single q a) *
    embedPeriod k second (AddMonoidAlgebra.single r b) =
    AddMonoidAlgebra.single (q+r) (AddMonoidAlgebra.single r (a*b)) := by
  rw [embedPeriod_single,embedPeriod_single,freq,freq,zero_mul,one_mul,
    AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_mul_single,zero_add]

#print axioms origin_push
#print axioms independent
end Side
end
end HigherReconstruction.DiagonalOrdinary
