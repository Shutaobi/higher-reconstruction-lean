import HigherReconstruction.HHBarCharPolyJetProduct31

/-! Associativity of the actual descended multiplication, obtained by
taking three old polynomial representatives and the original associativity. -/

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

theorem literalPolyJetPMul_assoc31 (M : Omission T b) (S : Finset I) (h : S ⊆ T)
    (a c i j : Bool) (N : ℕ) {p q r m n : ℤ} (e : p + q = m) (e' : m + r = n)
    (x : M.literalPolyJetHomTerm31 S h i j N p)
    (y : M.literalPolyJetHomTerm31 S h c i N q)
    (z : M.literalPolyJetHomTerm31 S h a c N r) :
    M.literalPolyJetPMul31 S h a c j N e' (M.literalPolyJetPMul31 S h c i j N e x y) z =
      M.literalPolyJetPMul31 S h a i j N (show p + (q + r) = n by omega) x
        (M.literalPolyJetPMul31 S h a c i N rfl y z) := by
  obtain ⟨x₀, hx⟩ := (principalScalarSub31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) p).mkQ_surjective x
  obtain ⟨y₀, hy⟩ := (principalScalarSub31 (M.morphisms c i S h) (_root_.Polynomial.X ^ N) q).mkQ_surjective y
  obtain ⟨z₀, hz⟩ := (principalScalarSub31 (M.morphisms a c S h) (_root_.Polynomial.X ^ N) r).mkQ_surjective z
  change principalScalarReduction31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) p x₀ = x at hx
  change principalScalarReduction31 (M.morphisms c i S h) (_root_.Polynomial.X ^ N) q y₀ = y at hy
  change principalScalarReduction31 (M.morphisms a c S h) (_root_.Polynomial.X ^ N) r z₀ = z at hz
  rw [← hx, ← hy, ← hz]
  simpa only [M.literalPolyJetPMul_mk31] using
    congrArg (principalScalarReduction31 (M.morphisms a j S h) (_root_.Polynomial.X ^ N) n)
      (pmul_assoc S e e' x₀ y₀ z₀)

#print axioms literalPolyJetPMul_assoc31
end HigherReconstruction.Characteristic.K.Axis.Omission
