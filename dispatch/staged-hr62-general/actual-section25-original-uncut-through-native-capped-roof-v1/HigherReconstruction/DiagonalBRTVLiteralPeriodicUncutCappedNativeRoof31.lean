import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceCappedRoof31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicUncutToCappedAugComp31
import HigherReconstruction.DiagonalBRTVNativeBoundedProjectiveLiftOfAcyclicCone31

/-! The original infinite source refines the specified Coker roof
through its own finite Coker cap. The finite brutal complex is used
only to obtain the projective lift, not as a quasi augmentation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh DiagonalTower SYStalk SYStalk.StalkBounded

universe u

private theorem periodicNativeRoof_chainComp_assoc31 {R : Type u} [CommRing R]
    {A B C D : Cochain.{u,u} R} (h : Chain C D) (g : Chain B C) (f : Chain A B) :
    Chain.comp h (Chain.comp g f) = Chain.comp (Chain.comp h g) f := rfl

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool) (n : ℕ)

theorem actualLiteralFreeSourceUncutCappedNativeRoof31 {U : BoundedCoh R}
    (hn : -(n : ℤ) < U.lower)
    (p : U ⟶ object (actualLiteralConnectingCokerAt31 s Q initial 0))
    (hp : (quasiIso R) p) :
    let C := actualLiteralFreeSourceCapped31 s Q a initial n
    let N := actualLiteralConnectingCokerAt31 s Q initial 0
    let j := actualLiteralFreeSourceUncutToCappedChain31 s Q a initial n
    ∃ f : C ⟶ U, (quasiIso R) f ∧
      f ≫ p = (show C ⟶ object N from actualLiteralFreeSourceCappedAug31 s Q a initial n) ∧
      Quasi (Chain.comp (show Chain C.cochain U.cochain from f) j) ∧
      Chain.comp (show Chain U.cochain (StalkComplex.single N) from p)
        (Chain.comp (show Chain C.cochain U.cochain from f) j) =
          actualLiteralFreeSourceUncutAug31 s Q a initial := by
  obtain ⟨f, hf, hfp⟩ := actualLiteralFreeSourceCappedRoof31 s Q a initial n
    (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R) hn p hp
  let C := actualLiteralFreeSourceCapped31 s Q a initial n
  let N := actualLiteralConnectingCokerAt31 s Q initial 0
  let j := actualLiteralFreeSourceUncutToCappedChain31 s Q a initial n
  let g : Chain C.cochain U.cochain := f
  let t : Chain U.cochain (StalkComplex.single N) := p
  let b : Chain C.cochain (StalkComplex.single N) :=
    actualLiteralFreeSourceCappedAug31 s Q a initial n
  have htop : Chain.comp t g = b := hfp
  have hread : Chain.comp t (Chain.comp g j) = actualLiteralFreeSourceUncutAug31 s Q a initial := calc
    _ = Chain.comp (Chain.comp t g) j := periodicNativeRoof_chainComp_assoc31 t g j
    _ = Chain.comp b j :=
      congrArg (fun y : Chain C.cochain (StalkComplex.single N) => Chain.comp y j) htop
    _ = _ := actualLiteralFreeSourceUncutToCapped_aug_comp31 s Q a initial n
  have hcomp : Quasi (Chain.comp t (Chain.comp g j)) := by
    rw [hread]
    exact actualLiteralFreeSourceUncutAug_quasi31 s Q a initial
  exact ⟨f, hf, hfp, actualNativeCochainQuasiCancelRight31 (Chain.comp g j) t hp hcomp, hread⟩

#print axioms actualLiteralFreeSourceUncutCappedNativeRoof31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
