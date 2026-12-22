import HigherReconstruction.HHBarCharPolyJetHochArityZero31
import HigherReconstruction.HHBarCharPolyJetProduct31

/-! The genuine two endpoint actions of an arity-zero value on the same
mixed Hom i → j, and their signed endpoint part, not a full unary formula. -/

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
variable (M : Omission T b) (S : Finset I) (h : S ⊆ T) (N : ℕ)

def literalPolyJetHochZeroActions31 (i j : Bool) (p q : ℤ)
    (z : (M.literalPolyJetHochZeroPair31 S h N).X p) (f : M.literalPolyJetHomTerm31 S h i j N q) :
    M.literalPolyJetHomTerm31 S h i j N (p + 1 + q) ×
      M.literalPolyJetHomTerm31 S h i j N (p + 1 + q) :=
  (M.literalPolyJetPMul31 S h i j j N rfl ((M.literalPolyJetHochZeroRestrict31 S h N j).app p z) f,
    M.literalPolyJetPMul31 S h i i j N (show q + (p + 1) = p + 1 + q by omega)
      f ((M.literalPolyJetHochZeroRestrict31 S h N i).app p z))

theorem literalPolyJetHochZeroActions_reduce31 (i j : Bool) (p q : ℤ)
    (z : M.literalPolyHochZeroRep31 S h p) (f : (M.morphisms i j S h).X q) :
    M.literalPolyJetHochZeroActions31 S h N i j p q
        (M.literalPolyJetHochZeroReduce31 S h N p z) (M.literalPolyJetReduce31 S h i j N q f) =
    (M.literalPolyJetReduce31 S h i j N (p + 1 + q) (pmul S rfl (z j) f),
      M.literalPolyJetReduce31 S h i j N (p + 1 + q)
        (pmul S (show q + (p + 1) = p + 1 + q by omega) f (z i))) := by
  apply Prod.ext
  · exact M.literalPolyJetPMul_mk31 S h i j j N rfl (z j) f
  · exact M.literalPolyJetPMul_mk31 S h i i j N (show q + (p + 1) = p + 1 + q by omega) f (z i)

/-- Front uses the source (second component), back the target (first),
with signs verified on the frozen original singleton endpoint formula. -/
def literalPolyJetHochZeroEndpointSign31 (i j : Bool) (p q : ℤ)
    (z : (M.literalPolyJetHochZeroPair31 S h N).X p) (f : M.literalPolyJetHomTerm31 S h i j N q) :
    M.literalPolyJetHomTerm31 S h i j N (p + 1 + q) :=
  let acts := M.literalPolyJetHochZeroActions31 S h N i j p q z f
  twist (p + 1) (twist ((p + 1) * q) acts.2 - acts.1)

theorem literalPolyJetHochZeroEndpointSign_reduce31 (i j : Bool) (p q : ℤ)
    (z : M.literalPolyHochZeroRep31 S h p) (f : (M.morphisms i j S h).X q) :
    M.literalPolyJetHochZeroEndpointSign31 S h N i j p q
        (M.literalPolyJetHochZeroReduce31 S h N p z) (M.literalPolyJetReduce31 S h i j N q f) =
    M.literalPolyJetReduce31 S h i j N (p + 1 + q)
      (twist (p + 1) (twist ((p + 1) * q)
        (pmul S (show q + (p + 1) = p + 1 + q by omega) f (z i)) - pmul S rfl (z j) f)) := by
  have sg (d : ℤ) (x : (M.morphisms i j S h).X (p + 1 + q)) :
      M.literalPolyJetReduce31 S h i j N (p + 1 + q) (twist d x) =
        twist d (M.literalPolyJetReduce31 S h i j N (p + 1 + q) x) := by
    unfold twist
    split
    · rfl
    · exact map_neg _ _
  simp only [literalPolyJetHochZeroEndpointSign31, M.literalPolyJetHochZeroActions_reduce31, sg, map_sub]

#print axioms literalPolyJetHochZeroActions_reduce31
#print axioms literalPolyJetHochZeroEndpointSign_reduce31
end HigherReconstruction.Characteristic.K.Axis.Omission
