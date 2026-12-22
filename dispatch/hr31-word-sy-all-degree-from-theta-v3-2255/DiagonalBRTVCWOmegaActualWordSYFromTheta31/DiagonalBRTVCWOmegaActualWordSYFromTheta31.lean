import HigherReconstruction.DiagonalBRTVCWOmegaActualWordThetaPerfSame31
import HigherReconstruction.DiagonalBRTVActualWordHZeroEquivalence31
import HigherReconstruction.DiagonalBRTVNativeWordShifts31
import HigherReconstruction.DiagonalBRTVBoundedWordTargetFromHZero31

/-! The unchanged, identity-on-labels Word→SY evaluator has bijective
cohomology maps in every degree when the actual Θ out of the same
native qPerf is fully faithful. Functorial cancellation is done before
reading the native Hom tags, so no localization object transport is
hidden in an expensive definitional equality. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh BoundedQuotient
open DiagonalClasses (H)
open BoundedSingularHom (CW73FirstDerivedHomInvariant31)
universe u v w u' v' w'

private theorem rightFunctor_bijective_via_composite31
    {C : Type u} {D : Type v} {E : Type w}
    [Category.{u'} C] [Category.{v'} D] [Category.{w'} E]
    (P : C ⥤ D) (F : D ⥤ E) (T : C ⥤ E)
    (hp : Function.Surjective P.obj) (same : P ⋙ F = T)
    [P.Full] [T.Full] [T.Faithful] (X Y : D) :
    Function.Bijective (fun f : X ⟶ Y => F.map f) := by
  letI : (P ⋙ F).Full := by rw [same]; infer_instance
  letI : (P ⋙ F).Faithful := by rw [same]; infer_instance
  obtain ⟨A,rfl⟩ := hp X
  obtain ⟨B,rfl⟩ := hp Y
  constructor
  · intro x y h
    obtain ⟨a,rfl⟩ := P.map_surjective x
    obtain ⟨b,rfl⟩ := P.map_surjective y
    have hab : a = b := (P ⋙ F).map_injective h
    exact congrArg (fun f : A ⟶ B => P.map f) hab
  · intro f
    obtain ⟨g,hg⟩ := (P ⋙ F).map_surjective f
    exact ⟨P.map g,hg⟩

variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (hCW : CW73FirstDerivedHomInvariant31 k R)
local notation "K" => nativePerfectK31 R
local notation "SY" => actualSYTable31 k (R:=R)
local notation "G" => actualSYWordTargetGen31 k hCW
local notation "hd" => actualSYWordTarget_zeroComm31 k hCW
local notation "hi" => actualSYWordTarget_id31 k hCW
local notation "hm" => actualSYWordTarget_zeroMul31 k hCW
local notation "he" => actualSYWordTarget_epsDiff31 k hCW

abbrev actualSYWordOnH31 (A B : BoundedCoh R) (n : ℤ) :
    H (nativeWordCochain31 k K A B) n →ₗ[k] H ((SY).hom A B) n :=
  wordTargetH31 k K G hd hi hm he A B n

def ActualSYThetaNativeFullFaithful31 : Prop :=
  (nativeThetaHZeroAfterPerf31 k hCW).Full ∧ (nativeThetaHZeroAfterPerf31 k hCW).Faithful

private theorem actualWordPerf_obj_surjective31 :
    Function.Surjective (wordImageAfterPerf31 (R:=R) k).obj := by
  rintro ⟨A⟩
  refine ⟨(qAc R ⋙ qPerf31 R).obj A, ?_⟩
  exact congrArg (fun F : BoundedCoh R ⥤ WordHZeroObj31 k K => F.obj A)
    (nativeWordHZero_afterPerf_fac31 (R:=R) k)

theorem actualSYWordTableHZero_bijective_on_tags31
    (hΘ : ActualSYThetaNativeFullFaithful31 k hCW) (X Y : WordHZeroObj31 k K) :
    Function.Bijective (fun f : X ⟶ Y =>
      (actualSYWordHZeroFunctor31 k hCW ⋙ actualSYHZeroFromTable31 k).map f) := by
  letI : (nativeThetaHZeroAfterPerf31 k hCW).Full := hΘ.1
  letI : (nativeThetaHZeroAfterPerf31 k hCW).Faithful := hΘ.2
  exact rightFunctor_bijective_via_composite31 (wordImageAfterPerf31 (R:=R) k)
    (actualSYWordHZeroFunctor31 k hCW ⋙ actualSYHZeroFromTable31 k)
    (nativeThetaHZeroAfterPerf31 k hCW) (actualWordPerf_obj_surjective31 (R:=R) k)
    (actualSYWordTheta_afterPerf_same31 k hCW) X Y

theorem actualSYWordOnHZero_bijective31 (hΘ : ActualSYThetaNativeFullFaithful31 k hCW)
    (A B : BoundedCoh R) :
    Function.Bijective (actualSYWordOnH31 k hCW A B 0) := by
  let l := nativeWordStandardHZeroEquiv31 k K A B
  have h : Function.Bijective (fun x : WordHZero31 k K A B =>
      actualSYWordOnH31 k hCW A B 0 (l x)) :=
    actualSYWordTableHZero_bijective_on_tags31 k hCW hΘ ⟨A⟩ ⟨B⟩
  have he : ((fun x : WordHZero31 k K A B => actualSYWordOnH31 k hCW A B 0 (l x)) ∘ ⇑l.symm) =
      (fun x => actualSYWordOnH31 k hCW A B 0 x) := by
    funext x
    change actualSYWordOnH31 k hCW A B 0 (l (l.symm x)) = actualSYWordOnH31 k hCW A B 0 x
    rw [LinearEquiv.apply_symm_apply]
  have hb := h.comp l.symm.bijective
  rw [he] at hb
  exact hb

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

#print axioms actualSYWordTableHZero_bijective_on_tags31
#print axioms actualSYWordOnHZero_bijective31
#print axioms actualSYWordOnH_bijective31
#print axioms actualSYWordCohomologyEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
