import HigherReconstruction.PaperJoins.Sec051GenericActualCoefficientReadTransport
import HigherReconstruction.PaperJoins.Sec051OriginalCechSandwichAtNativeLayers
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport PrincipalExt.InjectiveRead
attribute [local instance] cechKModule51
universe u

section UnitRead
variable {k R B : Type u} [Field k] [CommRing R] [Algebra k R] [Ring B] [Algebra R B]
variable (t : R)
-- True unit action on the unreduced Cech cokernel. No regularity of t.
theorem actualCechDualLeftUnit51 (w : originalCechOmega51 k R B t) :
    cechDualAct51 k R B t (LinearMap.mulRight R (1 : B)) w = w := by
  apply LinearMap.ext
  intro z
  obtain ⟨n,b,rfl⟩ := Loc.rep t B z
  change w (Loc.onH t B (LinearMap.mulRight R (1 : B)) (Loc.layer t B n b)) =
    w (Loc.layer t B n b)
  rw [Loc.onH_layer]
  change w (Loc.layer t B n (b*1)) = w (Loc.layer t B n b)
  rw [mul_one]

theorem actualCechDualRightUnit51 (w : originalCechOmega51 k R B t) :
    cechDualAct51 k R B t (LinearMap.mulLeft R (1 : B)) w = w := by
  apply LinearMap.ext
  intro z
  obtain ⟨n,b,rfl⟩ := Loc.rep t B z
  change w (Loc.onH t B (LinearMap.mulLeft R (1 : B)) (Loc.layer t B n b)) =
    w (Loc.layer t B n b)
  rw [Loc.onH_layer]
  change w (Loc.layer t B n (1*b)) = w (Loc.layer t B n b)
  rw [one_mul]
end UnitRead

-- Exactly the same precomposition action as intrinsicGammaDualAct51
-- when the genuine native sandwich is supplied.
def pointDualPrecomp51 {k X : Type u} [Field k] [AddCommGroup X] [Module k X]
    (v : Module.End k X) : Module.End k (X →ₗ[k] k) where
  toFun w := w.comp v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section RawOddPointTransport
-- Work only with abstract H, A, X, and the genuine old/new maps.
-- No dependent HAdjoin words or Pack is part of these point lemmas.
variable {k R A B H X : Type u} [Field k] [CommRing R] [Algebra k R]
variable [Ring A] [Algebra k A] [Ring B] [Algebra R B] [Algebra k B]
variable [AddCommGroup H] [Module k H] [AddCommGroup X] [Module k X]
variable (t : R) (β : B ≃ₐ[k] A)
variable (U : H ≃ₗ[k] originalCechOmega51 k R B t)
variable (E : H ≃ₗ[k] (X →ₗ[k] k))
variable (ml : A → H → H) (mr : H → A → H)
variable (act : A → A → Module.End k X)
variable (oldL : ∀ a x, U (ml a x) = cechDualAct51 k R B t
    (LinearMap.mulRight R (β.symm a)) (U x))
variable (oldR : ∀ x a, U (mr x a) = cechDualAct51 k R B t
    (LinearMap.mulLeft R (β.symm a)) (U x))
variable (mixed : ∀ (a b : A) (x : H) (z : X),
    E (mr (ml a x) b) z = E x (act a b z))

-- The original odd unit law is recovered from the old genuine action
-- and U.injective, not supplied by the caller.
include oldL oldR mixed in
theorem nativeOddLeftPoint51 (a : A) (w : originalCechOmega51 k R B t) (z : X) :
    E (U.symm (cechDualAct51 k R B t (LinearMap.mulRight R (β.symm a)) w)) z =
      E (U.symm w) (act a 1 z) := by
  obtain ⟨x,rfl⟩ := U.surjective w
  have ru (y : H) : mr y 1 = y := by
    apply U.injective
    exact (oldR y 1).trans (by
      simpa only [map_one] using actualCechDualRightUnit51 t (U y))
  have h : E (ml a x) z = E x (act a 1 z) := by
    simpa only [ru] using mixed a 1 x z
  rw [← oldL a x]
  simpa only [LinearEquiv.symm_apply_apply] using h

include oldL oldR mixed in
theorem nativeOddRightPoint51 (a : A) (w : originalCechOmega51 k R B t) (z : X) :
    E (U.symm (cechDualAct51 k R B t (LinearMap.mulLeft R (β.symm a)) w)) z =
      E (U.symm w) (act 1 a z) := by
  obtain ⟨x,rfl⟩ := U.surjective w
  have lu (y : H) : ml 1 y = y := by
    apply U.injective
    exact (oldL 1 y).trans (by
      simpa only [map_one] using actualCechDualLeftUnit51 t (U y))
  have h : E (mr x a) z = E x (act 1 a z) := by
    simpa only [lu] using mixed 1 a x z
  rw [← oldR x a]
  simpa only [LinearEquiv.symm_apply_apply] using h

include oldL oldR mixed in
theorem nativeCechSidesOfOddPointLaws51 :
    CechToActualDualSides51 t β (U.symm.trans E)
      (fun a => pointDualPrecomp51 (act a 1)) (fun b => pointDualPrecomp51 (act 1 b)) :=
  ⟨fun a w => LinearMap.ext (nativeOddLeftPoint51 t β U E ml mr act oldL oldR mixed a w),
    fun a w => LinearMap.ext (nativeOddRightPoint51 t β U E ml mr act oldL oldR mixed a w)⟩
end RawOddPointTransport

section ActualOddRead
variable {k R B Λ D X : Type u} [Field k] [CommRing R] [Algebra k R]
variable [Ring B] [Algebra R B] [Algebra k B] [Ring Λ] [Algebra k Λ]
variable [Ring D] [Algebra k D] [AddCommGroup X] [Module k X]
variable (W : HAdjoin.Data k Λ) (P : Pack k W.words.fragment.H0)
variable (β : B ≃ₐ[k] W.words.fragment.H0) (t : R)
variable (s : OriginalCoefficientAtCech51 (k:=k) (R:=R) (B:=B) (Λ:=Λ) W P β t D)
variable (E : COS.H (full W) (-1) ≃ₗ[k] (X →ₗ[k] k))
variable (act : W.words.fragment.H0 → W.words.fragment.H0 → Module.End k X)

-- Derived from the original odd geometric comparison; not any choice
-- of geometric normalization on a different algebra.
def oddPointToNativeRead51 : originalCechOmega51 k R B t ≃ₗ[k] (X →ₗ[k] k) :=
  (s.geometric.e.trans s.coefficient).symm.trans E
def oddPointNativeLeft51 (a : W.words.fragment.H0) : Module.End k (X →ₗ[k] k) :=
  pointDualPrecomp51 (act a 1)
def oddPointNativeRight51 (b : W.words.fragment.H0) : Module.End k (X →ₗ[k] k) :=
  pointDualPrecomp51 (act 1 b)

-- Fully pointwise mixed action is the already established input. No
-- Cech transport is supplied by the caller.
variable (mixed : ∀ (a b : W.words.fragment.H0) (x : COS.H (full W) (-1)) (z : X),
    E (multiply (multiply ((fullH0 W).symm a) x rfl) ((fullH0 W).symm b) rfl) z
      = E x (act a b z))

-- Two separate theorem-level consequences; no full geometry aggregate.
def oddPointNativeEnd51 :=
  actualCoefficientEndAfterRead51 W P β t s
    (oddPointToNativeRead51 W P β t s E)
    (oddPointNativeLeft51 W act) (oddPointNativeRight51 W act)
    (nativeCechSidesOfOddPointLaws51 t β (s.geometric.e.trans s.coefficient) E
      (fun a x => multiply ((fullH0 W).symm a) x rfl)
      (fun x b => multiply x ((fullH0 W).symm b) rfl)
      act s.left s.right mixed)

def oddPointNativeNormalization51 :=
  actualCoefficientNormalizationAfterRead51 W P β t s
    (oddPointToNativeRead51 W P β t s E)
    (oddPointNativeLeft51 W act) (oddPointNativeRight51 W act)
    (nativeCechSidesOfOddPointLaws51 t β (s.geometric.e.trans s.coefficient) E
      (fun a x => multiply ((fullH0 W).symm a) x rfl)
      (fun x b => multiply x ((fullH0 W).symm b) rfl)
      act s.left s.right mixed)
end ActualOddRead

#print axioms nativeOddLeftPoint51
#print axioms nativeOddRightPoint51
#print axioms nativeCechSidesOfOddPointLaws51
#print axioms oddPointNativeEnd51
#print axioms oddPointNativeNormalization51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
