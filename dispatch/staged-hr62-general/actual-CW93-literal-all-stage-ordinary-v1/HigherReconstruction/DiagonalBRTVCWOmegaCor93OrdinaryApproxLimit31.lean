import HigherReconstruction.DiagonalBRTVCWBoundedSingularCofinal31
import HigherReconstruction.DiagonalBRTVCWOmegaActualThetaPerfUniqueness31

/-! The ordinary Θ arrow uses the literal filtration-zero cochain and
its actual (9.1) iterates, rather than an unspecified lift of its class.
At every Ω stage that very iterate is closed and gives the identical
arrow in the same actual SY. The marked comparison square is then
read through the exact original qAc/qPerf functor equality. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh
open DiagonalTower (Chain)
open DiagonalClasses (cycles cls onCycles onH onH_cls)
open BoundedSingularStageComplex (stageComplex firstIngress)
open BoundedSingularHom (cochain thetaCycle rise riseChain31 ofStage j_rise31 CW73FirstDerivedHomInvariant31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

def nativeCW93OrdinaryApprox31 (f : A ⟶ B) (t : ℕ) : cycles (stageComplex k A B t) 0 :=
  onCycles (riseChain31 k A B (Nat.zero_le t)) 0
    (onCycles (firstIngress k A B) 0 (BoundedFirstY.thetaCycle k (A:=A) (B:=B) f))

theorem nativeCW93OrdinaryApprox_val31 (f : A ⟶ B) (t : ℕ) :
    (nativeCW93OrdinaryApprox31 k f t).val =
      rise k A B 0 0 t (Nat.zero_le t) (BoundedTheta.thetaChain k (A:=A) (B:=B) f) := rfl

theorem nativeCW93OrdinaryApprox_limitCycle31 (f : A ⟶ B) (t : ℕ) :
    onCycles (ofStage k A B t) 0 (nativeCW93OrdinaryApprox31 k f t) =
      thetaCycle k (A:=A) (B:=B) f := by
  apply Subtype.ext
  exact j_rise31 k A B 0 (Nat.zero_le t) (BoundedTheta.thetaChain k (A:=A) (B:=B) f)

theorem nativeCW93OrdinaryApprox_read31 (f : A ⟶ B) (t : ℕ) :
    (nativeThetaHZeroFunctor31 k).map f =
      (onH (ofStage k A B t) 0 (cls (stageComplex k A B t) 0 (nativeCW93OrdinaryApprox31 k f t)) :
        (nativeThetaHZeroFunctor31 k).obj A ⟶ (nativeThetaHZeroFunctor31 k).obj B) := by
  rw [nativeThetaHZero_map31 k f, onH_cls, nativeCW93OrdinaryApprox_limitCycle31]
  rfl

def nativeCW93OrdinaryApproxObjIso31 (hCW : CW73FirstDerivedHomInvariant31 k R) (A : BoundedCoh R) :
    (nativeThetaHZeroAfterPerf31 k hCW).obj ((qAc R ⋙ qPerf31 R).obj A) ≅
      (nativeThetaHZeroFunctor31 k).obj A :=
  (eqToIso (nativeThetaHZero_afterPerf_fac31 k hCW)).app A

theorem nativeCW93OrdinaryApprox_originalWord31
    (hCW : CW73FirstDerivedHomInvariant31 k R) (f : A ⟶ B) (t : ℕ) :
    (nativeThetaHZeroAfterPerf31 k hCW).map ((qAc R ⋙ qPerf31 R).map f) ≫
      (nativeCW93OrdinaryApproxObjIso31 k hCW B).hom =
      (nativeCW93OrdinaryApproxObjIso31 k hCW A).hom ≫
      (onH (ofStage k A B t) 0 (cls (stageComplex k A B t) 0 (nativeCW93OrdinaryApprox31 k f t)) :
        (nativeThetaHZeroFunctor31 k).obj A ⟶ (nativeThetaHZeroFunctor31 k).obj B) := by
  rw [← nativeCW93OrdinaryApprox_read31 k f t]
  exact (eqToIso (nativeThetaHZero_afterPerf_fac31 k hCW)).hom.naturality f

#print axioms nativeCW93OrdinaryApprox_limitCycle31
#print axioms nativeCW93OrdinaryApprox_read31
#print axioms nativeCW93OrdinaryApprox_originalWord31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
