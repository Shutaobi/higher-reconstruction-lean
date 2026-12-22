import HigherReconstruction.DiagonalBRTVSYStalkColimitProduct
import HigherReconstruction.DiagonalBRTVSYStalkBarIngress

/-!
# The actual chain-map representatives in the singular Yoneda limit

Read the verified R-linear normalized bar cochain at the outer unit
and inject it at stage zero in the existing k-module direct limit.
Closedness, the true unit, and composition on selected stalk chain
maps are read on these actual cochains (before H0 or any comparison).
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ColimitIngress

open scoped TensorProduct
open DiagonalTower (Chain)
open GenericLimit (ZeroLimit jZero jPlus dOut dOut_apply_of)
open ColimitProduct (multiply multiply_stage unit)

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

local instance stalkR (M : Coh R) : Module R (stage k M 0) :=
  inferInstanceAs (Module R M.M)

local instance stalkTower (M : Coh R) : IsScalarTower k R (stage k M 0) where
  smul_assoc c r x := by
    change (c • r) • (show M.M from x) =
      (algebraMap k R c) • (r • (show M.M from x))
    rw [Algebra.smul_def, mul_smul]

variable {M N T : Coh R}

/-- (7.2) on the actual arity-zero bar map, not a fresh closed row. -/
def barRead (a : Chain (StalkComplex.single M) (StalkComplex.single N)) : Row k M N 0 :=
  let f : BarIngress.BarZero k M →ₗ[R] stage k N 0 := BarIngress.thetaBar k a
  (f.restrictScalars k).comp (TensorProduct.mk k R (stage k M 0) 1)

theorem barRead_same (a : Chain (StalkComplex.single M) (StalkComplex.single N)) :
    barRead k a = StalkComplex.thetaZero k a := by
  apply LinearMap.ext
  intro x
  exact BarIngress.thetaBar_read k a x

def representative (a : Chain (StalkComplex.single M) (StalkComplex.single N)) :
    ZeroLimit k M N :=
  jZero k M N 0 (barRead k a)

theorem representative_closed (a : Chain (StalkComplex.single M) (StalkComplex.single N)) :
    dOut k M N (representative k a) = 0 := by
  rw [representative, barRead_same, dOut_apply_of]
  change jPlus k M N 0 (GenericTransition.dZero k M (N:=N) 0
    (atZero k (M:=M) (N:=N) (a.app 0))) = 0
  rw [GenericZeroIngress.dZero_at_actual, map_zero]

theorem representative_unit (M : Coh R) :
    representative k (M:=M) (N:=M) (Chain.id (StalkComplex.single M)) = unit k M := by
  rw [representative, barRead_same, unit]
  exact congrArg (jZero k M M 0) (atZero_id k (M:=M))

theorem representative_compose (a : Chain (StalkComplex.single M) (StalkComplex.single N))
    (b : Chain (StalkComplex.single N) (StalkComplex.single T)) :
    multiply k M N T (representative k b) (representative k a) =
      representative k (Chain.comp b a) := by
  simp only [representative, barRead_same, multiply_stage]
  exact congrArg (jZero k M T 0)
    (atZero_comp k (M:=M) (N:=N) (T:=T) (a.app 0) (b.app 0)).symm

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone

variable {I : Type u} [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}

theorem selected_representative (s : Fibre k R F)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b) :
    representative k (M:=s.cokernel (point hb)) (N:=Coh.residue R) (StalkComplex.selectedChain k s h hb) =
      jZero k (s.cokernel (point hb)) (Coh.residue R) 0
        (atZero k (M:=s.cokernel (point hb)) (N:=Coh.residue R) (s.comparison h hb)) := by
  rw [representative, barRead_same]
  exact congrArg (jZero k (s.cokernel (point hb)) (Coh.residue R) 0)
    (StalkComplex.thetaZero_morphism k (s.comparison h hb))

#print axioms barRead_same
#print axioms representative_closed
#print axioms representative_unit
#print axioms representative_compose
#print axioms selected_representative

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ColimitIngress
end
