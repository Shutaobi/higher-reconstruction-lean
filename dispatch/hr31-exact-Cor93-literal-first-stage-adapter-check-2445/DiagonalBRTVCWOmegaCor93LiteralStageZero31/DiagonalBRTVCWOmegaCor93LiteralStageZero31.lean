import HigherReconstruction.DiagonalBRTVCWOmegaActualCor93Transport31

/-! The exact ordinary-chain normalization of the reference Chen–Wang functor.
Prop. 7.3 represents an ordinary chain map in filtration degree zero;
§9 and Prop. 9.1 use the stage-zero inclusion of this very Θ. Cor. 9.3
restricts it to the finite singularity category (E semisimple, R left
Noetherian). The stated reference equivalence itself is not constructed
here. On that input, only literal ordinary maps and endpoint
identifications are needed, not an all-roof naturality assumption or
the desired fullness of the actual descended functor. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh
open DiagonalTower (Chain)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

def CW93OrdinaryStageZero31
    (C : SecondDerived31 R ≌ ActualSYHZeroObj31 k R)
    (e : ∀ A : BoundedCoh R, C.functor.obj ((qAc R ⋙ qPerf31 R).obj A) ≅
      (nativeThetaHZeroFunctor31 k).obj A) : Prop :=
  ∀ ⦃A B : BoundedCoh R⦄ (f : A ⟶ B),
    C.functor.map ((qAc R ⋙ qPerf31 R).map f) ≫ (e B).hom =
      (e A).hom ≫ (boundedThetaHZero31 k (show Chain A.cochain B.cochain from f) :
        (nativeThetaHZeroFunctor31 k).obj A ⟶ (nativeThetaHZeroFunctor31 k).obj B)

def nativeCW93_iso_of_literal_ordinary31
    (C : SecondDerived31 R ≌ ActualSYHZeroObj31 k R)
    (e : ∀ A : BoundedCoh R, C.functor.obj ((qAc R ⋙ qPerf31 R).obj A) ≅
      (nativeThetaHZeroFunctor31 k).obj A)
    (h : CW93OrdinaryStageZero31 k C e) :
    (qAc R ⋙ qPerf31 R) ⋙ C.functor ≅ nativeThetaHZeroFunctor31 k :=
  NatIso.ofComponents e (by
    intro A B f
    change C.functor.map ((qAc R ⋙ qPerf31 R).map f) ≫ (e B).hom =
      (e A).hom ≫ (nativeThetaHZeroFunctor31 k).map f
    rw [nativeThetaHZero_map31]
    exact h f)

theorem nativeCW93_literal_ordinary_of_iso31
    (C : SecondDerived31 R ≌ ActualSYHZeroObj31 k R)
    (h : (qAc R ⋙ qPerf31 R) ⋙ C.functor ≅ nativeThetaHZeroFunctor31 k) :
    CW93OrdinaryStageZero31 k C (fun A => h.app A) := by
  intro A B f
  rw [← nativeThetaHZero_map31 k f]
  exact h.hom.naturality f

#print axioms nativeCW93_iso_of_literal_ordinary31
#print axioms nativeCW93_literal_ordinary_of_iso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
