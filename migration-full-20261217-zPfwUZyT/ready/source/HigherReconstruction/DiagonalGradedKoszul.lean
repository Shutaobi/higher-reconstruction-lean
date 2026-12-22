import HigherReconstruction.DiagonalGradedPick

/-!
# The actual target Koszul cochain complex

Axes are in degree +1; a homogeneous Laurent monomial in u contributes
twice its exponent. Scalar restriction uses the literal specialization
s=1,z=y, leaving the Laurent period free. No parity-only regrading.
-/
namespace HigherReconstruction.DiagonalForms
noncomputable section
open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedMixedReduction
open CompletedMixedCoordinates CorrectedCycleLifts CorrectedLiftProduct
open FormalDiagonalHessian FormalSeriesPartial KoszulHessian SpecializedDiagonalWeights
open DiagonalWeights DiagonalEnd
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
open DiagonalWick DiagonalWord DiagonalTower
variable (F : P k I)

scoped instance base : Module (Coeff k I) (targetExt k I) :=
  Module.compHom _ ((specialize (k := k) (I := I)).comp put)

omit [DecidableEq I] in
theorem smul_base (r : Coeff k I) (x : targetExt k I) :
    r • x = specialize (put r) • x := rfl

def forms (k : Type u) (I : Type v) [Field k] [Fintype I] [DecidableEq I] (n : ℤ) :
    Submodule (Coeff k I) (targetExt k I) where
  carrier := {x | Form (Axis k I) n x}
  zero_mem' := Form.zero _ _
  add_mem' := by intro x y hx hy; exact Form.add hx hy
  smul_mem' := by
    intro r x hx
    rw [smul_base]
    have h : Mono 0 (specialize (put r)) := DiagonalScalar.spec_degree _ _ (Mono.base _)
    exact (zero_add n : (0:ℤ)+n=n) ▸ Form.smul h (show Form (Axis k I) n x from hx)

variable [CharZero k]

theorem d_degree {n : ℤ} {x : targetExt k I} (hx : Form (Axis k I) n x) :
    Form (Axis k I) (n+1) (koszul F x) := by
  have h := project_degree F (delta_degree (embedPotential F) n _ (lift_degree F hx))
  rw [← projectEnd_chain,project_liftEnd] at h
  exact h

def d (n : ℤ) : forms k I n →ₗ[Coeff k I] forms k I (n+1) where
  toFun x := ⟨koszul F x.val,d_degree F x.property⟩
  map_add' x y := Subtype.ext (map_add (koszul F) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (koszul F) (specialize (put r)) x.val)

def complex : Cochain.{max u v,max u v} (Coeff k I) where
  X n := forms k I n
  d := d F
  dd _ x := Subtype.ext (CliffordAlgebra.contractLeft_contractLeft (row (diagonalWeight F)) x.val)

theorem d_apply {n : ℤ} (x : (complex F).X n) :
    ((complex F).d n x).val = koszul F x.val := rfl

#print axioms d_degree
#print axioms complex
end
end HigherReconstruction.DiagonalForms
