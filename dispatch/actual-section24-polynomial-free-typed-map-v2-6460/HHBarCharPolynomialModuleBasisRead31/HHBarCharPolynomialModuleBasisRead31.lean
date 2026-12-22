import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Basis.Defs

/-! Coordinate evaluation for the polynomial extension of a chosen vector-space basis.
Only finite support is used; the basis index need not be finite. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Polys

universe u v w
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {ι : Type w}

def polynomialModuleReadScalar31 (f : V →ₗ[k] k) :
    PolynomialModule k V →ₗ[_root_.Polynomial k] _root_.Polynomial k := by
  let g : PolynomialModule k V →ₗ[_root_.Polynomial k] PolynomialModule k k :=
    { toFun := PolynomialModule.map k f
      map_add' := fun x y => map_add (PolynomialModule.map k f) x y
      map_smul' := by
        intro a x
        change PolynomialModule.map k f (a • x) = a • PolynomialModule.map k f x
        have hself : algebraMap k k = RingHom.id k := rfl
        simpa only [hself, _root_.Polynomial.map_id] using
          PolynomialModule.map_smul k f a x }
  exact (PolynomialModule.equivPolynomialSelf (R := k)).toLinearMap.comp g

theorem polynomialModuleReadScalar_single31 (f : V →ₗ[k] k) (x : V) :
    polynomialModuleReadScalar31 f (PolynomialModule.single k 0 x) = _root_.Polynomial.C (f x) := by
  change PolynomialModule.equivPolynomialSelf
      (PolynomialModule.map k f (PolynomialModule.single k 0 x)) = _
  rw [PolynomialModule.map_single, PolynomialModule.equivPolynomialSelf_apply_eq,
    PolynomialModule.equivPolynomial_single, _root_.Polynomial.monomial_zero_left]

def polynomialModuleAssemble31 (b : Module.Basis ι k V) :
    (ι →₀ _root_.Polynomial k) →ₗ[_root_.Polynomial k] PolynomialModule k V :=
  Finsupp.linearCombination (_root_.Polynomial k) (fun i => PolynomialModule.single k 0 (b i))

theorem polynomialModuleAssemble_read31 (b : Module.Basis ι k V) (i : ι)
    (x : ι →₀ _root_.Polynomial k) :
    polynomialModuleReadScalar31 (b.coord i) (polynomialModuleAssemble31 b x) = x i := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.zero_apply]
  | add x y hx hy => simp only [map_add, hx, hy, Finsupp.add_apply]
  | single j a =>
    rw [polynomialModuleAssemble31, Finsupp.linearCombination_single, map_smul,
      polynomialModuleReadScalar_single31, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases e : j = i
    · simp only [Finsupp.single_apply, if_pos e, map_one, smul_eq_mul, mul_one]
    · simp only [Finsupp.single_apply, if_neg e, map_zero, smul_zero]

theorem polynomialModuleAssemble_injective31 (b : Module.Basis ι k V) :
    Function.Injective (polynomialModuleAssemble31 b) := by
  intro x y h
  apply Finsupp.ext
  intro i
  exact (polynomialModuleAssemble_read31 b i x).symm.trans
    ((congrArg (polynomialModuleReadScalar31 (b.coord i)) h).trans
      (polynomialModuleAssemble_read31 b i y))

#print axioms polynomialModuleReadScalar_single31
#print axioms polynomialModuleAssemble_read31
#print axioms polynomialModuleAssemble_injective31
end HigherReconstruction.Characteristic.K.Polys
