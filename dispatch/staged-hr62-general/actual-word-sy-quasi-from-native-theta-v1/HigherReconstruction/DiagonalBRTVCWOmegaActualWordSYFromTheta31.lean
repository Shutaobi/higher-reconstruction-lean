import HigherReconstruction.DiagonalBRTVCWOmegaActualWordThetaPerfSame31
import HigherReconstruction.DiagonalBRTVActualWordHZeroEquivalence31
import HigherReconstruction.DiagonalBRTVNativeWordShifts31
import HigherReconstruction.DiagonalBRTVBoundedWordTargetFromHZero31

/-! The actual Word→SY evaluator on the same object labels is a
cohomology equivalence in every degree if the canonical native Θ
out of the very same qPerf has bijective H⁰ maps. This does not assert
the latter input, a comparison with the paper's separate marked model,
or transport of a Hochschild structure. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31

open CategoryTheory BoundedCoh BoundedQuotient
open DiagonalClasses (H)
open BoundedSingularHom (CW73FirstDerivedHomInvariant31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (hCW : CW73FirstDerivedHomInvariant31 k R)
local notation "K" => nativePerfectK31 R
local notation "Q" => qAc R ⋙ qPerf31 R
local notation "SY" => actualSYTable31 k (R:=R)
local notation "G" => actualSYWordTargetGen31 k hCW
local notation "hd" => actualSYWordTarget_zeroComm31 k hCW
local notation "hi" => actualSYWordTarget_id31 k hCW
local notation "hm" => actualSYWordTarget_zeroMul31 k hCW
local notation "he" => actualSYWordTarget_epsDiff31 k hCW

abbrev actualSYWordOnH31 (A B : BoundedCoh R) (n : ℤ) :
    H (nativeWordCochain31 k K A B) n →ₗ[k] H ((SY).hom A B) n :=
  wordTargetH31 k K G hd hi hm he A B n

theorem actualSYWordOnH_ordinary_qPerf31 {A B : BoundedCoh R}
    (f : (Q).obj A ⟶ (Q).obj B) :
    actualSYWordOnH31 k hCW A B 0
        (nativeWordStandardHZeroEquiv31 k K A B ((wordImageAfterPerf31 k).map f)) =
      (nativeThetaHZeroAfterPerf31 k hCW).map f := by
  have h := Functor.hcongr_hom (actualSYWordTheta_afterPerf_same31 k hCW) f
  exact eq_of_heq h

def ActualSYThetaNativeFullFaithful31 : Prop :=
  ∀ (A B : BoundedCoh R), Function.Bijective
    (fun f : (Q).obj A ⟶ (Q).obj B => (nativeThetaHZeroAfterPerf31 k hCW).map f)

theorem actualSYWordOnHZero_bijective31 (hΘ : ActualSYThetaNativeFullFaithful31 k hCW)
    (A B : BoundedCoh R) :
    Function.Bijective (actualSYWordOnH31 k hCW A B 0) := by
  let l := nativeWordStandardHZeroEquiv31 k K A B
  let P := wordImageAfterPerf31 (R:=R) k
  let j := actualSYWordOnH31 k hCW A B 0
  constructor
  · intro x y hxy
    obtain ⟨x₀,hx⟩ := l.surjective x
    obtain ⟨y₀,hy⟩ := l.surjective y
    obtain ⟨f,hf⟩ := actualWordHZero_qPerf_full_on31 k (A:=A) (B:=B) x₀
    obtain ⟨g,hg⟩ := actualWordHZero_qPerf_full_on31 k (A:=A) (B:=B) y₀
    have hf' : l (P.map f) = x := (congrArg l hf).trans hx
    have hg' : l (P.map g) = y := (congrArg l hg).trans hy
    have hfg : (nativeThetaHZeroAfterPerf31 k hCW).map f =
        (nativeThetaHZeroAfterPerf31 k hCW).map g := by
      rw [← actualSYWordOnH_ordinary_qPerf31 k hCW (A:=A) (B:=B) f,
        ← actualSYWordOnH_ordinary_qPerf31 k hCW (A:=A) (B:=B) g]
      exact (congrArg j hf').trans (hxy.trans (congrArg j hg').symm)
    exact hf'.symm.trans ((congrArg (fun z => l (P.map z)) ((hΘ A B).injective hfg)).trans hg')
  · intro y
    obtain ⟨f,hf⟩ := (hΘ A B).surjective y
    exact ⟨l (P.map f), (actualSYWordOnH_ordinary_qPerf31 k hCW f).trans hf⟩

theorem actualSYWordOnH_bijective31 (hΘ : ActualSYThetaNativeFullFaithful31 k hCW)
    (A B : BoundedCoh R) (n : ℤ) :
    Function.Bijective (actualSYWordOnH31 k hCW A B n) :=
  wordTargetH_bijective_from_HZero31 k K G hd hi hm he
    (nativeWordShifts_actual31 k K) (actualSYWordOnHZero_bijective31 k hCW hΘ) A B n

def actualSYWordCohomologyEquiv31 (hΘ : ActualSYThetaNativeFullFaithful31 k hCW)
    (A B : BoundedCoh R) (n : ℤ) :
    H (nativeWordCochain31 k K A B) n ≃ₗ[k] H ((SY).hom A B) n :=
  LinearEquiv.ofBijective (actualSYWordOnH31 k hCW A B n)
    (actualSYWordOnH_bijective31 k hCW hΘ A B n)

#print axioms actualSYWordOnH_ordinary_qPerf31
#print axioms actualSYWordOnHZero_bijective31
#print axioms actualSYWordOnH_bijective31
#print axioms actualSYWordCohomologyEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
