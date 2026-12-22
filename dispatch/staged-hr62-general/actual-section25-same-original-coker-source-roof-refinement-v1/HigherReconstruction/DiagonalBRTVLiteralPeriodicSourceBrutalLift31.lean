import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceAug31
import HigherReconstruction.DiagonalBRTVNativeStalkUpperZeroHomotopyEq31
import HigherReconstruction.DiagonalBRTVNativeProjectiveQAcHomOntoStacks0649_31

/-! On the original finite projective slice, the cited bounded-projective
lifting property lifts the specified augmentation along the given quasi.
Because the target is the original stalk and source X^1=0, its result
commutes as a literal chain map, not only modulo homotopy. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh DiagonalTower SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool) (n : ℕ)

theorem actualLiteralFreeSourceBrutalLift31 {U : BoundedCoh R}
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
    (p : U ⟶ object (actualLiteralConnectingCokerAt31 s Q initial 0)) (hp : (quasiIso R) p) :
    ∃ f : actualLiteralFreeSourceBrutal31 s Q a initial n ⟶ U,
      f ≫ p = (show actualLiteralFreeSourceBrutal31 s Q a initial n ⟶
        object (actualLiteralConnectingCokerAt31 s Q initial 0) from actualLiteralFreeSourceBrutalAug31 s Q a initial n) := by
  let B := actualLiteralFreeSourceBrutal31 s Q a initial n
  let M := actualLiteralConnectingCokerAt31 s Q initial 0
  let b : B ⟶ object M := actualLiteralFreeSourceBrutalAug31 s Q a initial n
  obtain ⟨f,hf⟩ := hLift (actualLiteralFreeSourceBrutal_projective31 s Q a initial n) p hp b
  let T := actualLiteralFreeSourceRows31 s Q a initial
  have h₁ : Subsingleton (B.cochain.X 1) :=
    actualNativeNegativeNatCutBounded_pos31 T n (actualNativeNegativeNatZeroCap31 T n) 1 (by decide)
  exact ⟨f, actualNativeStalkChain_eq_of_homotopy_and_subsingletonOne31 M (f ≫ p) b hf h₁⟩

#print axioms actualLiteralFreeSourceBrutalLift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
