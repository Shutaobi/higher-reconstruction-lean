import HigherReconstruction.DiagonalBRTVNativeRawCoverLiftGlobal31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicUncutLiftTopRow31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicUncutTermProjective31
import HigherReconstruction.DiagonalBRTVNativeCochainQuasiCancelRight31

/-! Lift the original uncut periodic augmentation to the given native
stalk roof without replacing the uncut domain by a finite complex.
The raw lift keeps its actual top map, commutes with the given
augmentation as a literal chain map, and is quasi. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre

open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh DiagonalTower SYStalk SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}

theorem actualLiteralFreeSourceUncutLiftRaw31
    (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool)
    {U : BoundedCoh R} (p : U ⟶ object (actualLiteralConnectingCokerAt31 s Q initial 0))
    (hp : (quasiIso R) p) :
    let P₀ := actualNativeNegativeNatCochain31 (actualLiteralFreeSourceRows31 s Q a initial)
    let N := actualLiteralConnectingCokerAt31 s Q initial 0
    let f : Chain U.cochain (StalkComplex.single N) := p
    let g : Chain P₀ (StalkComplex.single N) := actualLiteralFreeSourceUncutAug31 s Q a initial
    ∃ (e₀ : P₀.X 0 →ₗ[R] U.cochain.X 0) (L : Chain P₀ U.cochain),
      (∀ x, f.app 0 (e₀ x) = g.app 0 x) ∧
      (∀ x, U.cochain.d 0 (e₀ x) = 0) ∧
      L.app 0 = e₀ ∧ Chain.comp f L = g ∧ Quasi L := by
  intro P₀ N f g
  have hf : Cover f := actualNativeQuasiToStalk_cover31 N f hp
  obtain ⟨e₀,he₀,hd₀⟩ := actualLiteralFreeSourceUncutLift_topRow31 s Q a initial p hp
  let c₀ : RawCoverLiftCell31 f g 0 := {
    current := e₀
    successor := 0
    hits := he₀
    comm x := by
      change U.cochain.d 0 (e₀ x) = (0 : U.cochain.X ((0 : ℤ) + 1))
      exact hd₀ x
  }
  obtain ⟨hAbove,hProj⟩ := actualLiteralFreeSourceUncut_boundedAboveProjective31 s Q a initial
  obtain ⟨L,hcomp,htop⟩ := actualRawProjectiveUpperCoverLift31 hf hProj c₀ hAbove
  have hg : Quasi g := actualLiteralFreeSourceUncutAug_quasi31 s Q a initial
  have hq : Quasi (Chain.comp f L) := hcomp.symm ▸ hg
  exact ⟨e₀,L,he₀,hd₀,htop,hcomp,actualNativeCochainQuasiCancelRight31 L f hp hq⟩

#print axioms actualLiteralFreeSourceUncutLiftRaw31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
