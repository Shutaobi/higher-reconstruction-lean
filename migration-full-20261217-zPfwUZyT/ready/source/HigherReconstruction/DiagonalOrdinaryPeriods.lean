import HigherReconstruction.DiagonalScalarMatrix
import HigherReconstruction.SpecializedDiagonalWeights

/-!
# Both uncompleted period embeddings into S

On each Laurent monomial the first map substitutes z and leaves u
unchanged, the second substitutes y and sends u to su. Neither map
passes through the diagonal quotient. Each is split by specialization.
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
open FormalDiagonalCoordinates SpecializedDiagonalWeights LaurentEvaluateOne

inductive Side where
  | first
  | second

namespace Side

def axes : Side → I → Coeff k I
  | first => z
  | second => y

def freq : Side → ℤ
  | first => 0
  | second => 1

variable (t : Side)
theorem good : HasSubst (axes (k := k) (I := I) t) := by
  cases t <;> exact hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)

def insert : P k I →+* Coeff k I :=
  (substAlgHom (good t)).toRingHom.comp (MvPowerSeries.map (algebraMap k (Periodic k)))

theorem insert_apply (F : P k I) : t.insert F = subst (axes t) (embedPotential F) :=
  substAlgHom_apply (good t) (embedPotential F)

theorem insert_X (i : I) : t.insert (X i : P k I) = axes t i := by
  rw [insert_apply,embedPotential,map_X,subst_X (good t)]

theorem close_insert (F : P k I) : closeHom (t.insert F) = embedPotential F := by
  rw [insert_apply,closeHom,substAlgHom_apply,
    subst_comp_subst_apply (good t) close_ok]
  have h : (fun i => subst (close (R := Periodic k)) (axes (k := k) t i)) =
      (X : I → P (Periodic k) I) := by
    funext i
    cases t
    · exact subst_X close_ok (Sum.inl i)
    · exact subst_X close_ok (Sum.inr i)
  rw [h,subst_self,id_eq]

theorem spec_insert (F : P k I) : baseSpec (t.insert F) = F := by
  change evalSeries k (closeHom (t.insert F)) = _
  rw [close_insert,evalSeries_embed]

def factor (q : ℤ) : Coeff k I := MvPowerSeries.C (AddMonoidAlgebra.single (freq t * q) 1)

omit [Fintype I] in
theorem factor_add (q r : ℤ) :
    factor (k := k) (I := I) t (q+r) = factor t q * factor t r := by
  rw [factor,factor,factor,← map_mul,AddMonoidAlgebra.single_mul_single,mul_one,mul_add]

omit [Fintype I] in
theorem factor_zero : factor (k := k) (I := I) t 0 = 1 := by
  rw [factor,mul_zero]
  exact map_one (MvPowerSeries.C : Periodic k →+* Coeff k I)

theorem spec_factor (q : ℤ) : baseSpec (factor (k := k) (I := I) t q) = 1 := by
  change evalSeries k (closeHom (factor (k := k) (I := I) t q)) = _
  rw [factor,closeConst,evalSeries,map_C]
  change MvPowerSeries.C (evalOne k (AddMonoidAlgebra.single _ 1)) = _
  rw [evalOne_single,map_one]

def pulse : Multiplicative ℤ →* S k I where
  toFun n := AddMonoidAlgebra.single n.toAdd (factor t n.toAdd)
  map_one' := by
    change AddMonoidAlgebra.single 0 (factor t 0) = (1 : S k I)
    rw [factor_zero]
    rfl
  map_mul' m n := by
    change AddMonoidAlgebra.single (m.toAdd+n.toAdd)
      (factor t (m.toAdd+n.toAdd)) = _
    rw [factor_add,AddMonoidAlgebra.single_mul_single]

def liftCoeffs : Target k I →+* S k I :=
  AddMonoidAlgebra.liftNCRingHom (put.comp (insert t)) (pulse t)
    (fun _ _ => mul_comm _ _)

theorem lift_single (q : ℤ) (a : P k I) :
    liftCoeffs t (AddMonoidAlgebra.single q a) = AddMonoidAlgebra.single q (insert t a * factor t q) := by
  rw [liftCoeffs,AddMonoidAlgebra.liftNCRingHom_single]
  change AddMonoidAlgebra.single 0 (insert t a) * AddMonoidAlgebra.single q (factor t q) = _
  rw [AddMonoidAlgebra.single_mul_single,zero_add]

theorem spec_lift (x : Target k I) : specialize (liftCoeffs t x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | single q a =>
    change specialize (liftCoeffs t (AddMonoidAlgebra.single q a)) = AddMonoidAlgebra.single q a
    rw [lift_single,specialize,AddMonoidAlgebra.mapRangeRingHom_single,map_mul,
      spec_insert,spec_factor,mul_one]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem lift_homogeneous (n : ℤ) (x : Target k I) (hx : Mono n x) :
    Mono n (liftCoeffs t x) := by
  by_cases h : 2*(n/2) = n
  · rw [hx.pack,lift_single]
    exact Mono.single _ _ h
  · rw [hx.odd_zero h,map_zero]
    exact Mono.zero n

#print axioms lift_single
#print axioms spec_lift
#print axioms lift_homogeneous
end Side
end
end HigherReconstruction.DiagonalOrdinary
