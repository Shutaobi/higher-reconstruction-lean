import HigherReconstruction.DiagonalBRTVFibreCoextendNativeGoodShiftHOne31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneAddEquiv31

/-! Use the verified linear representative read and its bijectivity
to augment the same good bottom by the very same coefficient quotient R. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I
variable [Fintype I]

def actualFibreQuotientHomHOneReadLinearEquiv31 (s : Fibre k R F) (a : Affine F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0) (hι : Function.Injective ι)
    (h₀ : Function.Exact ι (J.d 0)) (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (hJ₀ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J 0)) :
    DiagonalClasses.H (actualFibreQuotientHomCochain31 s J) (0+1) ≃ₗ[R] R :=
  LinearEquiv.ofBijective (actualFibreCoextendDegreeOneReadOnClasses31 s J ι hι h₀ h₁)
    (actualFibreCoextendDegreeOneReadOnClasses_bijective31 s a J ι hι h₀ h₁ hJ₀)

def actualFibreQuotientHomGoodShiftAugCycles31 (s : Fibre k R F) (a : Affine F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0) (hι : Function.Injective ι)
    (h₀ : Function.Exact ι (J.d 0)) (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (hJ₀ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J 0)) : R ≃ₗ[R] actualFibreQuotientHomGoodShiftZeroCycles31 s J :=
  (actualFibreQuotientHomHOneReadLinearEquiv31 s a J ι hι h₀ h₁ hJ₀).symm.trans
    (actualFibreQuotientHomHOneGoodZeroEquiv31 s J)

def actualFibreQuotientHomGoodShiftAug31 (s : Fibre k R F) (a : Affine F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0) (hι : Function.Injective ι)
    (h₀ : Function.Exact ι (J.d 0)) (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (hJ₀ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J 0)) : R →ₗ[R] actualFibreQuotientHomDegreeOneCokernel31 s J :=
  (actualFibreQuotientHomGoodShiftZeroCycles31 s J).subtype.comp
    (actualFibreQuotientHomGoodShiftAugCycles31 s a J ι hι h₀ h₁ hJ₀).toLinearMap

theorem actualFibreQuotientHomGoodShiftAug_injective31 (s : Fibre k R F) (a : Affine F)
    (J : Cochain.{u,u} (P k I)) (ι : P k I →ₗ[P k I] J.X 0) (hι : Function.Injective ι)
    (h₀ : Function.Exact ι (J.d 0)) (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (hJ₀ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J 0)) :
    Function.Injective (actualFibreQuotientHomGoodShiftAug31 s a J ι hι h₀ h₁ hJ₀) :=
  (actualFibreQuotientHomGoodShiftZeroCycles31 s J).subtype_injective.comp
    (actualFibreQuotientHomGoodShiftAugCycles31 s a J ι hι h₀ h₁ hJ₀).injective

theorem actualFibreQuotientHomGoodShiftAug_exact31 (s : Fibre k R F) (a : Affine F)
    (J : Cochain.{u,u} (P k I)) (ι : P k I →ₗ[P k I] J.X 0) (hι : Function.Injective ι)
    (h₀ : Function.Exact ι (J.d 0)) (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (hJ₀ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J 0)) :
    Function.Exact (actualFibreQuotientHomGoodShiftAug31 s a J ι hι h₀ h₁ hJ₀)
      (actualFibreQuotientHomGoodShiftDZero31 s J) := by
  apply LinearMap.exact_iff.mpr
  ext z
  let f := actualFibreQuotientHomGoodShiftAugCycles31 s a J ι hι h₀ h₁ hJ₀
  change z ∈ actualFibreQuotientHomGoodShiftZeroCycles31 s J ↔
    ∃ r : R, (f r).val = z
  constructor
  · intro hz
    obtain ⟨r,hr⟩ := f.surjective ⟨z,hz⟩
    exact ⟨r, congrArg (fun t : actualFibreQuotientHomGoodShiftZeroCycles31 s J => t.val) hr⟩
  · rintro ⟨r,rfl⟩
    exact (f r).property

theorem actualFibreQuotientHomGoodShiftAug_read31 (s : Fibre k R F) (a : Affine F)
    (J : Cochain.{u,u} (P k I)) (ι : P k I →ₗ[P k I] J.X 0) (hι : Function.Injective ι)
    (h₀ : Function.Exact ι (J.d 0)) (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (hJ₀ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J 0))
    (z : DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1)) {r : R}
    (hr : actualFibreCoextendDegreeOneRead31 s J ι z.val r) :
    actualFibreQuotientHomGoodShiftAug31 s a J ι hι h₀ h₁ hJ₀ r =
      (LinearMap.range ((actualFibreQuotientHomCochain31 s J).d 0)).mkQ z.val := by
  let c := DiagonalClasses.cls (actualFibreQuotientHomCochain31 s J) (0+1) z
  let l := actualFibreQuotientHomHOneReadLinearEquiv31 s a J ι hι h₀ h₁ hJ₀
  let u := actualFibreQuotientHomHOneGoodZeroEquiv31 s J
  have h : l c = r := actualFibreCoextendDegreeOneReadOnClasses_read31 s J ι hι h₀ h₁ z hr
  have hBack : l.symm r = c := (congrArg l.symm h.symm).trans (l.symm_apply_apply c)
  change (u (l.symm r)).val = _
  exact (congrArg (fun c' : DiagonalClasses.H (actualFibreQuotientHomCochain31 s J) (0+1) => (u c').val)
    hBack).trans (actualFibreQuotientHomHOneGoodZeroEquiv_cls_val31 s J z)

#print axioms actualFibreQuotientHomHOneReadLinearEquiv31
#print axioms actualFibreQuotientHomGoodShiftAug_injective31
#print axioms actualFibreQuotientHomGoodShiftAug_exact31
#print axioms actualFibreQuotientHomGoodShiftAug_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
