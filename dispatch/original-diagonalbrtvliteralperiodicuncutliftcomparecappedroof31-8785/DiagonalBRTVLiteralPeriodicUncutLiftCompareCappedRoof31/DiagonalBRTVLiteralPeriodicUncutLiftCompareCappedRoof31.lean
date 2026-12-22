import HigherReconstruction.DiagonalBRTVLiteralPeriodicUncutLiftRaw31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicUncutCappedNativeRoof31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicUncutLiftRelativeHomotopy31

/-! Compare the direct raw lift with the lift through the original Coker
cap for one and the same native stalk denominator. The difference is a
signed degree-minus-one boundary in the actual kernel of that denominator.
Only the capped intermediate is bounded. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh DiagonalTower SYStalk SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}

theorem actualLiteralFreeSourceUncutLift_compareCappedRoof31
    (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool) (n : ℕ)
    {U : BoundedCoh R} (hn : -(n : ℤ) < U.lower)
    (p : U ⟶ object (actualLiteralConnectingCokerAt31 s Q initial 0)) (hp : (quasiIso R) p) :
    let P₀ := actualNativeNegativeNatCochain31 (actualLiteralFreeSourceRows31 s Q a initial)
    let N := actualLiteralConnectingCokerAt31 s Q initial 0
    let C := actualLiteralFreeSourceCapped31 s Q a initial n
    let t : Chain U.cochain (StalkComplex.single N) := p
    let j : Chain P₀ C.cochain := actualLiteralFreeSourceUncutToCappedChain31 s Q a initial n
    let b : Chain P₀ (StalkComplex.single N) := actualLiteralFreeSourceUncutAug31 s Q a initial
    ∃ (f : C ⟶ U) (L : Chain P₀ U.cochain),
      (quasiIso R) f ∧
      f ≫ p = (show C ⟶ object N from actualLiteralFreeSourceCappedAug31 s Q a initial n) ∧
      Quasi L ∧ Chain.comp t L = b ∧
      let M := Chain.comp (show Chain C.cochain U.cochain from f) j
      Quasi M ∧ Chain.comp t M = b ∧
      ∃ H : ∀ r : ℤ, P₀.X (r + 1) →ₗ[R] U.cochain.X r,
        (∀ (r : ℤ) (x : P₀.X (r + 1)), t.app r (H r x) = 0) ∧
        ∀ (r : ℤ) (x : P₀.X (r + 1)),
          L.app (r + 1) x - M.app (r + 1) x =
            U.cochain.d r (H r x) + H (r + 1) (P₀.d (r + 1) x) := by
  intro P₀ N C t j b
  obtain ⟨f,hf,hfp,hfquasi,hfcomp⟩ :=
    actualLiteralFreeSourceUncutCappedNativeRoof31 s Q a initial n hn p hp
  obtain ⟨_,L,_,_,_,hLcomp,hLquasi⟩ := actualLiteralFreeSourceUncutLiftRaw31 s Q a initial p hp
  let M : Chain P₀ U.cochain := Chain.comp (show Chain C.cochain U.cochain from f) j
  have hMcomp : Chain.comp t M = b := hfcomp
  have h :=
    actualLiteralFreeSourceUncutLift_relativeHomotopy31 s Q a initial p hp L M hLcomp hMcomp
  exact ⟨f,L,hf,hfp,hLquasi,hLcomp,hfquasi,hMcomp,h⟩

#print axioms actualLiteralFreeSourceUncutLift_compareCappedRoof31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
