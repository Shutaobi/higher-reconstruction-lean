import HigherReconstruction.DiagonalTensorMultiplicative
import HigherReconstruction.DiagonalTensorLeibniz
import HigherReconstruction.DiagonalDGAChange
import HigherReconstruction.DiagonalOrdinaryRestriction

/-!
# The unital quasi-isomorphism of genuine dg algebras and the diagonal module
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
open DiagonalTower DiagonalRight DiagonalPhi
variable {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalTensor Side
open DiagonalPoint DiagonalResidue
open DiagonalDGA DiagonalEnriched

def ordinaryAlgebra (b : I → P k I) : DiagonalDGA.Algebra.{u,max u v} k where
  c := ordinaryK b
  u := unitB b
  m := ordinaryMul b
  du := ordinary_d_unit b
  unit := ordinary_unit b
  assoc := ordinary_assoc b
  leibniz := ordinary_leibniz b

def absoluteAlgebra (b : I → P k I) : DiagonalDGA.Algebra.{u,max u v} k where
  c := absolute b
  u := absoluteUnit b
  m := absoluteMul b
  du := absolute_d_unit b
  unit := absolute_unit b
  assoc := absolute_assoc b
  leibniz := absolute_leibniz b

def completedAlgebra : DiagonalDGA.Algebra.{max u v,max u v} (Coeff k I) where
  c := Lc hb
  u := unitL hb
  m {p q n} e := (pull (Y hb) (Y hb) (Y hb) p q n e).flip
  du := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    rw [hom_apply]
    change (Y hb).D f - twist 0 ((Y hb).D f) = 0
    simp [twist]
  unit _ := ⟨rfl,rfl⟩
  assoc _ _ _ _ _ := rfl
  leibniz {p q n} e x y := by
    subst n
    exact pull_d (Y hb) (Y hb) (Y hb) p q x y

def dgAlpha : Morphism (constantMap k I) (absoluteAlgebra b) (completedAlgebra hb) where
  f := alpha hb
  one := alpha_one hb
  mul := alpha_mul hb

theorem dgAlpha_quasi (h : Nonlinear (embedPotential F))
    (κ : FieldKunneth.{u,max u v} k) : Quasi (dgAlpha hb).f := alpha_quasi hb h κ

variable [CharZero k]
abbrev diagonalModule : ModuleR (absoluteAlgebra b).source := (dgAlpha hb).res (asL hb)

theorem diagonal_action (n p q : ℤ) (x : (ordinaryK b).X n) (a : (ordinaryK b).X p)
    (c : (ordinaryK b).X q) :
    ((diagonalModule hb).act (X := ()) (Y := ()) n (p+q) _ rfl
      (simple b ⟨p,q,rfl⟩ a c) x).val =
      c.val * signOp q (x.val*a.val) := by
  change ((asL hb).act (X := ()) (Y := ()) n (p+q) _ rfl
      ((alpha hb).app (p+q) (simple b ⟨p,q,rfl⟩ a c)) x).val = _
  rw [alpha_simple]
  exact action_formula hb _ _ _ _ _ _

#print axioms ordinaryAlgebra
#print axioms absoluteAlgebra
#print axioms completedAlgebra
#print axioms dgAlpha
#print axioms dgAlpha_quasi
#print axioms diagonal_action
end
end HigherReconstruction.DiagonalOrdinary
