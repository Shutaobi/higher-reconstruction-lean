import HigherReconstruction.DiagonalOrdinaryAddress
import HigherReconstruction.DiagonalBiactionL
import HigherReconstruction.DiagonalAlgebraicTensor

/-!
# The independent left and right maps are k-linear, not S₀-linear

Linearize over the constants k before forming the algebraic tensor.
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

def constantMap (k I : Type*) [Field k] : k →+* Coeff k I :=
  MvPowerSeries.C.comp (algebraMap k (Periodic k))

abbrev Lk := DiagonalTensor.forget (constantMap k I) (Lc hb)

theorem insert_constant (t : Side) (c : k) :
    t.insert (MvPowerSeries.C c : P k I) = constantMap k I c := by
  rw [Side.insert_apply,embedPotential,map_C,← substAlgHom_apply (good t)]
  exact (substAlgHom (good t)).commutes ((algebraMap k (Periodic k)) c)

theorem push_constant (t : Side) (c : k) (x : ordinary k I) :
    t.push k I ((MvPowerSeries.C c : P k I) • x) = constantMap k I c • t.push k I x := by
  rw [← IsScalarTower.algebraMap_smul (Target k I) (MvPowerSeries.C c : P k I),
    ← IsScalarTower.algebraMap_smul (S k I) (constantMap k I c),push,change_smul]
  have hm : t.liftCoeffs (algebraMap (P k I) (Target k I) (MvPowerSeries.C c)) =
      put (constantMap k I c) := by
    change t.liftCoeffs (AddMonoidAlgebra.single 0 (MvPowerSeries.C c)) = _
    rw [lift_single,insert_constant,factor_zero,mul_one]
    rfl
  rw [hm]

def leftLinear (p : ℤ) : (ordinaryK b).X p →ₗ[k] (Lk hb).X p where
  toFun := leftOp hb p
  map_add' x y := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    change first.push k I (x.val + y.val) * f = first.push k I x.val * f + first.push k I y.val * f
    rw [(first.push k I).map_add,add_mul]
  map_smul' c x := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    change first.push k I ((MvPowerSeries.C c : P k I) • x.val) * f =
      constantMap k I c • (first.push k I x.val * f)
    rw [push_constant,smul_mul_assoc]

def rightLinear (p : ℤ) : (ordinaryK b).X p →ₗ[k] (Lk hb).X p where
  toFun := rightOp hb p
  map_add' x y := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    change signOp p f * second.push k I (x.val + y.val) =
      signOp p f * second.push k I x.val + signOp p f * second.push k I y.val
    rw [(second.push k I).map_add,mul_add]
  map_smul' c x := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    change signOp p f * second.push k I ((MvPowerSeries.C c : P k I) • x.val) =
      constantMap k I c • (signOp p f * second.push k I x.val)
    rw [push_constant,mul_smul_comm]

def compose (p q n : ℤ) (e : p+q=n) :
    (Lk hb).X p →ₗ[k] (Lk hb).X q →ₗ[k] (Lk hb).X n where
  toFun a := {
    toFun c := pull (Y hb) (Y hb) (Y hb) p q n e c a
    map_add' c d := map_add ((pull (Y hb) (Y hb) (Y hb) p q n e).flip a) c d
    map_smul' r c := map_smul ((pull (Y hb) (Y hb) (Y hb) p q n e).flip a) (constantMap k I r) (show (Lc hb).X q from c) }
  map_add' a b := LinearMap.ext fun c => map_add (pull (Y hb) (Y hb) (Y hb) p q n e c) a b
  map_smul' r a := LinearMap.ext fun c =>
    map_smul (pull (Y hb) (Y hb) (Y hb) p q n e c) (constantMap k I r) (show (Lc hb).X p from a)

def cell {n : ℤ} (i : Place n) :
    (ordinaryK b).X i.p →ₗ[k] (ordinaryK b).X i.q →ₗ[k] (Lk hb).X n :=
  (compose hb i.p i.q n i.sum).compl₁₂ (leftLinear hb _) (rightLinear hb _)

theorem cell_apply {n : ℤ} (i : Place n) (a : (ordinaryK b).X i.p)
    (c : (ordinaryK b).X i.q) (f : End (Coeff k I) I) :
    (cell hb i a c).val f = first.push k I a.val * (signOp i.q f * second.push k I c.val) := rfl

#print axioms push_constant
#print axioms cell
#print axioms cell_apply
end
end HigherReconstruction.DiagonalOrdinary
