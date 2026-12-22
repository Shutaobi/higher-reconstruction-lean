import HigherReconstruction.HHBarCharPolyJetMixedHomRead31
import HigherReconstruction.HHBarCharPolyJetAssoc31

/-! Componentwise mixed Hom composition with the actual homogeneous
reindex. Its compatibility with the original two-color product is not
defined by transport: the proof uses the actual descended associativity. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}
variable (M : Omission T b) (S : Finset I) (h : S ⊆ T) (i j l : Bool) (N : ℕ)

def literalPolyJetFamilyComp31 {p q m : ℤ} (e : p + q = m)
    (G : M.literalPolyJetYonedaFamily31 S h j l N p)
    (F : M.literalPolyJetYonedaFamily31 S h i j N q) :
    M.literalPolyJetYonedaFamily31 S h i l N m :=
  fun a t => (M.literalPolyJetMove31 S h a l N (show p + (q + t) = m + t by omega)).toLinearMap.comp
    ((G a (q + t)).comp (F a t))

private theorem move_comp_entry31 (a : Bool) {p q t s : ℤ} (e : p + (q + t) = s)
    (x : M.literalPolyJetHomTerm31 S h j l N p)
    (y : M.literalPolyJetHomTerm31 S h i j N q)
    (z : M.literalPolyJetHomTerm31 S h a i N t) :
    M.literalPolyJetMove31 S h a l N e
        (M.literalPolyJetPMul31 S h a j l N rfl x (M.literalPolyJetPMul31 S h a i j N rfl y z)) =
      M.literalPolyJetPMul31 S h a j l N e x (M.literalPolyJetPMul31 S h a i j N rfl y z) := by
  subst s
  rfl

theorem literalPolyJetMixedRead_comp_val31 {p q m : ℤ} (e : p + q = m)
    (x : M.literalPolyJetHomTerm31 S h j l N p)
    (y : M.literalPolyJetHomTerm31 S h i j N q) :
    M.literalPolyJetFamilyComp31 S h i j l N e
        (M.literalPolyJetMixedReadEquiv31 S h j l N p x).val
        (M.literalPolyJetMixedReadEquiv31 S h i j N q y).val =
      (M.literalPolyJetMixedReadEquiv31 S h i l N m
        (M.literalPolyJetPMul31 S h i j l N e x y)).val := by
  funext a t
  apply LinearMap.ext
  intro z
  change M.literalPolyJetMove31 S h a l N (show p + (q + t) = m + t by omega)
      ((M.literalPolyJetMixedReadEquiv31 S h j l N p x).val a (q + t)
        ((M.literalPolyJetMixedReadEquiv31 S h i j N q y).val a t z)) =
    (M.literalPolyJetMixedReadEquiv31 S h i l N m
      (M.literalPolyJetPMul31 S h i j l N e x y)).val a t z
  rw [M.literalPolyJetMixedRead_apply31 S h j l N p x a (q + t),
    M.literalPolyJetMixedRead_apply31 S h i j N q y a t,
    M.literalPolyJetMixedRead_apply31 S h i l N m (M.literalPolyJetPMul31 S h i j l N e x y) a t]
  rw [move_comp_entry31 M S h i j l N a]
  exact (M.literalPolyJetPMul_assoc31 S h a i j l N e (rfl : m + t = m + t) x y z).symm

#print axioms literalPolyJetFamilyComp31
#print axioms literalPolyJetMixedRead_comp_val31
end HigherReconstruction.Characteristic.K.Axis.Omission
