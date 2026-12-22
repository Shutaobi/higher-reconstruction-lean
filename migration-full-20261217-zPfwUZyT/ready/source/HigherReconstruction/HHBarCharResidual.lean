import HigherReconstruction.CorrectedCycleLifts

/-!
# Passing to constant coefficients of an exterior expression

An arbitrary semilinear functional along a split quotient of commutative
rings only sees the reduced exterior vector. The proof works on the
exterior algebra by left induction, with no basis change over a field
of fractions and no assumption about exactness of exterior powers.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.Residual
open CompletedDiagonalOperators CorrectedCycleLifts SemilinearExterior

variable {R T I N : Type*} [CommRing R] [CommRing T] [Fintype I]
  [AddCommGroup N] [Module T N] (φ : R →+* T) (ψ : T →+* R) (section_ : ∀ r, φ (ψ r) = r)

abbrev Forms (R I : Type*) [CommRing R] := Ext R (I → R)

def reduce (φ : R →+* T) : Forms R I →+* Forms T I :=
  SemilinearExterior.map φ (coeffVector φ)

omit [Fintype I] in
theorem reduce_ι (v : I → R) :
    reduce φ (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι T (fun i => φ (v i)) :=
  map_ι φ (coeffVector φ) v

omit [Fintype I] in
theorem reduce_smul (a : R) (z : Forms R I) :
    reduce φ (a • z) = φ a • reduce φ z := map_scalar φ (coeffVector φ) a z

include section_

theorem vector (f : (I → R) →ₛₗ[φ] N) (v : I → R) : f (fun i => ψ (φ (v i))) = f v := by
  classical
  have ev (x : I → R) : f x = ∑ i, φ (x i) • f (Pi.single i 1) := by
    have h : (∑ i, x i • (Pi.single i 1 : I → R)) = x := by
      funext a
      rw [Finset.sum_apply,Finset.sum_eq_single a]
      · rw [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
      · intro i _ hi; rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm hi),smul_zero]
      · simp
    conv_lhs => rw [← h,map_sum]
    simp only [map_smulₛₗ]
  rw [ev,ev v]
  simp only [section_]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 700000 in
theorem forms (f : Forms R I →ₛₗ[φ] N) (x : Forms R I) :
    f (reduce ψ (reduce φ x)) = f x := by
  induction x using CliffordAlgebra.left_induction generalizing f with
  | algebraMap r =>
    unfold reduce
    rw [map_coefficient,map_coefficient,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one,map_smulₛₗ,map_smulₛₗ,section_]
  | add x y hx hy => rw [(reduce φ).map_add,(reduce ψ).map_add,f.map_add,hx f,hy f,f.map_add]
  | ι_mul x v ih =>
    change f (reduce ψ (reduce φ (ExteriorAlgebra.ι R v * x))) = f (ExteriorAlgebra.ι R v * x)
    rw [map_mul,reduce_ι,map_mul,reduce_ι]
    let u : I → R := fun i => ψ (φ (v i))
    let left := f.comp (wedge (R:=R) u)
    let right := f.comp ((LinearMap.mul R (Forms R I)).flip x |>.comp (ExteriorAlgebra.ι R))
    exact (ih left).trans (vector φ ψ section_ right v)

theorem descend (f : Forms R I →ₛₗ[φ] N) {x y : Forms R I}
    (h : reduce φ x = reduce φ y) : f x = f y := by
  rw [← forms φ ψ section_ f x,← forms φ ψ section_ f y,h]

theorem vanish (f : Forms R I →ₛₗ[φ] N) {x : Forms R I}
    (h : reduce φ x = 0) : f x = 0 := by
  rw [← forms φ ψ section_ f x,h,map_zero,map_zero]

#print axioms forms
#print axioms descend
end HigherReconstruction.Characteristic.Residual
