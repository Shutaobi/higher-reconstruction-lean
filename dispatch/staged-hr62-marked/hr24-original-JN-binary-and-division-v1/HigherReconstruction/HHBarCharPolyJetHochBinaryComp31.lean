import HigherReconstruction.HHBarCharPolyJetDifferentialUnit31
import HigherReconstruction.HHBarCharPolyJetProduct31
import HigherReconstruction.HHBarCharPrismOriginalBinaryFace31

/-! The single adjacent composition term over the actual J_N, not
the whole arity-two differential. Input degrees p and q are unsuspended. -/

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
variable (M : Omission T b) (S : Finset I) (h : S ⊆ T) (N : ℕ) (i j l : Bool)

private def binaryCompSlot31 (s p q : ℤ)
    (F : M.literalPolyJetHomTerm31 S h i l N (p + q) →ₗ[RelativeJetRing k N]
      M.literalPolyJetHomTerm31 S h i l N (s + (p + q))) :
    M.literalPolyJetHomTerm31 S h j l N p →ₗ[RelativeJetRing k N]
      M.literalPolyJetHomTerm31 S h i j N q →ₗ[RelativeJetRing k N]
        M.literalPolyJetHomTerm31 S h i l N (s + (p + q)) where
  toFun x := F.comp (M.literalPolyJetPMul31 S h i j l N (rfl : p + q = p + q) x)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    let b := M.literalPolyJetPMul31 S h i j l N (rfl : p + q = p + q)
    change F (b (x + y) z) = F (b x z) + F (b y z)
    rw [map_add b, LinearMap.add_apply, map_add]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    let b := M.literalPolyJetPMul31 S h i j l N (rfl : p + q = p + q)
    change F (b (a • x) z) = a • F (b x z)
    rw [map_smul b, LinearMap.smul_apply, map_smul]

def literalPolyJetHochBinaryComp31 (s p q : ℤ)
    (F : M.literalPolyJetHomTerm31 S h i l N (p + q) →ₗ[RelativeJetRing k N]
      M.literalPolyJetHomTerm31 S h i l N (s + (p + q))) :
    M.literalPolyJetHomTerm31 S h j l N p →ₗ[RelativeJetRing k N]
      M.literalPolyJetHomTerm31 S h i j N q →ₗ[RelativeJetRing k N]
        M.literalPolyJetHomTerm31 S h i l N (s + (p + q)) :=
  twist (s + 1) (twist (p - 1) (binaryCompSlot31 M S h N i j l s p q F))

theorem literalPolyJetHochBinaryComp_apply31 (s p q : ℤ)
    (F : M.literalPolyJetHomTerm31 S h i l N (p + q) →ₗ[RelativeJetRing k N]
      M.literalPolyJetHomTerm31 S h i l N (s + (p + q)))
    (x : M.literalPolyJetHomTerm31 S h j l N p) (y : M.literalPolyJetHomTerm31 S h i j N q) :
    M.literalPolyJetHochBinaryComp31 S h N i j l s p q F x y =
      twist (s + 1) (F (M.literalPolyJetPMul31 S h i j l N rfl (twist (p - 1) x) y)) := by
  by_cases hx : (p - 1) % 2 = 0 <;> by_cases hs : (s + 1) % 2 = 0 <;>
    simp [literalPolyJetHochBinaryComp31, binaryCompSlot31, twist, hx, hs]

theorem literalPolyJetHochBinaryComp_reduce31 (s p q : ℤ)
    (F : M.literalPolyJetHomTerm31 S h i l N (p + q) →ₗ[RelativeJetRing k N]
      M.literalPolyJetHomTerm31 S h i l N (s + (p + q)))
    (x : (M.morphisms j l S h).X p) (y : (M.morphisms i j S h).X q) :
    M.literalPolyJetHochBinaryComp31 S h N i j l s p q F
      (M.literalPolyJetReduce31 S h j l N p x) (M.literalPolyJetReduce31 S h i j N q y) =
      twist (s + 1) (F (M.literalPolyJetReduce31 S h i l N (p + q)
        (pmul S rfl (twist (p - 1) x) y))) := by
  have hx : M.literalPolyJetReduce31 S h j l N p (twist (p - 1) x) =
      twist (p - 1) (M.literalPolyJetReduce31 S h j l N p x) := by
    unfold twist
    split
    · rfl
    · exact map_neg _ _
  rw [M.literalPolyJetHochBinaryComp_apply31 S h N i j l s p q, ← hx,
    M.literalPolyJetPMul_mk31 S h i j l N rfl (twist (p - 1) x) y]

#print axioms literalPolyJetHochBinaryComp_apply31
#print axioms literalPolyJetHochBinaryComp_reduce31
end HigherReconstruction.Characteristic.K.Axis.Omission
