import HigherReconstruction.PaperJoins.Sec051GenericLiteralIdentityCechTarget

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport
attribute [local instance] cechKModule51
universe u
variable {k R A B C : Type u} [Field k] [CommRing R] [Algebra k R]
    [Ring A] [Algebra k A] [Ring B] [Algebra R B] [Algebra k B]
    [Ring C] [Algebra R C] [Algebra k C] (t : R)
    (β : B ≃ₐ[k] A) (δ : C ≃ₐ[k] A)
    (J : originalCechOmega51 k R B t ≃ₗ[k] originalCechOmega51 k R C t)

/-- No dg word type is exposed when extracting the two genuine actions
from the already-known sandwich equation. -/
structure CechRecordSideChange51 : Prop where
  left : ∀ (a : A) (v : originalCechOmega51 k R B t),
    J (cechDualAct51 k R B t (LinearMap.mulRight R (β.symm a)) v) =
      cechDualAct51 k R C t (LinearMap.mulRight R (δ.symm a)) (J v)
  right : ∀ (a : A) (v : originalCechOmega51 k R B t),
    J (cechDualAct51 k R B t (LinearMap.mulLeft R (β.symm a)) v) =
      cechDualAct51 k R C t (LinearMap.mulLeft R (δ.symm a)) (J v)

theorem cechRecordSidesOfSandwich51
    (h : ∀ (a b : A) (v : originalCechOmega51 k R B t),
      J (cechDualAct51 k R B t ((LinearMap.mulLeft R (β.symm b)).comp
        (LinearMap.mulRight R (β.symm a))) v) =
      cechDualAct51 k R C t ((LinearMap.mulLeft R (δ.symm b)).comp
        (LinearMap.mulRight R (δ.symm a))) (J v)) :
    CechRecordSideChange51 t β δ J := by
  have hL {T : Type u} [Ring T] [Algebra R T] (d : T) :
      (LinearMap.mulLeft R (1 : T)).comp (LinearMap.mulRight R d) = LinearMap.mulRight R d :=
    LinearMap.ext fun v => one_mul (v*d)
  have hR {T : Type u} [Ring T] [Algebra R T] (d : T) :
      (LinearMap.mulLeft R d).comp (LinearMap.mulRight R (1 : T)) = LinearMap.mulLeft R d :=
    LinearMap.ext fun v => congrArg (fun z => d*z) (mul_one v)
  constructor
  · intro a v
    simpa only [map_one,hL] using h a 1 v
  · intro a v
    simpa only [map_one,hR] using h 1 a v

#print axioms cechRecordSidesOfSandwich51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
