import HigherReconstruction.HHBarCharPolyJetLeibnizRep31

/-! The native mixed Hom differential through the existing signed
representative Leibniz. No right-naturality or equalizer source is needed. -/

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

theorem literalPolyJetD_pmul31 (M : Omission T b) (S : Finset I) (h : S ⊆ T)
    (i j l : Bool) (N : ℕ) {p q n : ℤ} (e : p + q = n)
    (x : M.literalPolyJetHomTerm31 S h j l N p) (y : M.literalPolyJetHomTerm31 S h i j N q) :
    (M.literalPolyJetArrows31 S h i l N).d n (M.literalPolyJetPMul31 S h i j l N e x y) =
      M.literalPolyJetPMul31 S h i j l N (show p + 1 + q = n + 1 by omega)
        ((M.literalPolyJetArrows31 S h j l N).d p x) y +
      twist p (M.literalPolyJetPMul31 S h i j l N (show p + (q + 1) = n + 1 by omega)
        x ((M.literalPolyJetArrows31 S h i j N).d q y)) := by
  obtain ⟨x₀, hx⟩ := (principalScalarSub31 (M.morphisms j l S h) (_root_.Polynomial.X ^ N) p).mkQ_surjective x
  obtain ⟨y₀, hy⟩ := (principalScalarSub31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) q).mkQ_surjective y
  change M.literalPolyJetReduce31 S h j l N p x₀ = x at hx
  change M.literalPolyJetReduce31 S h i j N q y₀ = y at hy
  rw [← hx, ← hy]
  simpa only [M.literalPolyJetD_reduce31, M.literalPolyJetPMul_mk31] using
    M.literalPolyJetD_pmul_reduce31 S h i j l N e x₀ y₀

/-- The graded differential of the mixed left multiplication is left
multiplication by the differential of its same original coefficient. -/
theorem literalPolyJetMixedD_leftMul31 (M : Omission T b) (S : Finset I) (h : S ⊆ T)
    (i j l : Bool) (N : ℕ) {p q n : ℤ} (e : p + q = n)
    (x : M.literalPolyJetHomTerm31 S h j l N p) (y : M.literalPolyJetHomTerm31 S h i j N q) :
    (M.literalPolyJetArrows31 S h i l N).d n (M.literalPolyJetPMul31 S h i j l N e x y) -
      twist p (M.literalPolyJetPMul31 S h i j l N (show p + (q + 1) = n + 1 by omega)
        x ((M.literalPolyJetArrows31 S h i j N).d q y)) =
      M.literalPolyJetPMul31 S h i j l N (show p + 1 + q = n + 1 by omega)
        ((M.literalPolyJetArrows31 S h j l N).d p x) y := by
  rw [M.literalPolyJetD_pmul31 S h i j l N e x y, add_sub_cancel_right]

#print axioms literalPolyJetD_pmul31
#print axioms literalPolyJetMixedD_leftMul31
end HigherReconstruction.Characteristic.K.Axis.Omission
