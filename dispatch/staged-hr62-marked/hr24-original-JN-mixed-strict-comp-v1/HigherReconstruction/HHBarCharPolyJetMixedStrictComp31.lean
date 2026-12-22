import HigherReconstruction.HHBarCharPolyJetMixedStrictCompRead31

/-! The componentwise composition stays in the actual fully graded
right-natural Hom terms, and strictly preserves the original product. -/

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

def literalPolyJetRightNaturalComp31 {p q m : ℤ} (e : p + q = m)
    (G : ↥(M.literalPolyJetRightNaturalSub31 S h j l N p))
    (F : ↥(M.literalPolyJetRightNaturalSub31 S h i j N q)) :
    ↥(M.literalPolyJetRightNaturalSub31 S h i l N m) :=
  ⟨M.literalPolyJetFamilyComp31 S h i j l N e G.val F.val, by
    obtain ⟨x, rfl⟩ := (M.literalPolyJetMixedReadEquiv31 S h j l N p).surjective G
    obtain ⟨y, rfl⟩ := (M.literalPolyJetMixedReadEquiv31 S h i j N q).surjective F
    rw [M.literalPolyJetMixedRead_comp_val31 S h i j l N e x y]
    exact (M.literalPolyJetMixedReadEquiv31 S h i l N m
      (M.literalPolyJetPMul31 S h i j l N e x y)).property⟩

theorem literalPolyJetMixedRead_comp31 {p q m : ℤ} (e : p + q = m)
    (x : M.literalPolyJetHomTerm31 S h j l N p)
    (y : M.literalPolyJetHomTerm31 S h i j N q) :
    M.literalPolyJetRightNaturalComp31 S h i j l N e
        (M.literalPolyJetMixedReadEquiv31 S h j l N p x)
        (M.literalPolyJetMixedReadEquiv31 S h i j N q y) =
      M.literalPolyJetMixedReadEquiv31 S h i l N m
        (M.literalPolyJetPMul31 S h i j l N e x y) :=
  Subtype.ext (M.literalPolyJetMixedRead_comp_val31 S h i j l N e x y)

#print axioms literalPolyJetRightNaturalComp31
#print axioms literalPolyJetMixedRead_comp31
end HigherReconstruction.Characteristic.K.Axis.Omission
