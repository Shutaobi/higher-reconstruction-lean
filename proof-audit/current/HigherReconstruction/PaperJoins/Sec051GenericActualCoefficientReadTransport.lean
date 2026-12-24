import HigherReconstruction.PaperJoins.Sec051GenericCechRecordOnOtherNumerator

/- Transport the old *already proved* end ring and unique central unit to an
arbitrary actual coefficient, conditional only on commutation with its
actual two action operators. This is generic transport, not a new model
for local cohomology or for the geometric record. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport
attribute [local instance] cechKModule51
universe u
section GenericSides
variable {k R A B C V : Type u} [Field k] [CommRing R] [Algebra k R]
    [Ring A] [Algebra k A] [Ring B] [Algebra R B] [Algebra k B]
    [Ring C] [Algebra R C] [Algebra k C] [AddCommGroup V] [Module k V]
    (t : R) (β : B ≃ₐ[k] A) (δ : C ≃ₐ[k] A)

structure CechToActualDualSides51 (J : originalCechOmega51 k R B t ≃ₗ[k] V)
    (L T : A → Module.End k V) : Prop where
  left : ∀ (a : A) (w : originalCechOmega51 k R B t),
    J (cechDualAct51 k R B t (LinearMap.mulRight R (β.symm a)) w) = L a (J w)
  right : ∀ (a : A) (w : originalCechOmega51 k R B t),
    J (cechDualAct51 k R B t (LinearMap.mulLeft R (β.symm a)) w) = T a (J w)

theorem cechToActualDualSidesOfSandwich51
    (J : originalCechOmega51 k R B t ≃ₗ[k] V)
    (act : A → A → Module.End k V)
    (h : ∀ (a b : A) (w : originalCechOmega51 k R B t),
      J (cechDualAct51 k R B t ((LinearMap.mulLeft R (β.symm b)).comp
        (LinearMap.mulRight R (β.symm a))) w) = act a b (J w)) :
    CechToActualDualSides51 t β J (fun a => act a 1) (fun b => act 1 b) := by
  have hL (d : B) :
      (LinearMap.mulLeft R (1 : B)).comp (LinearMap.mulRight R d) = LinearMap.mulRight R d :=
    LinearMap.ext fun v => one_mul (v*d)
  have hR (d : B) :
      (LinearMap.mulLeft R d).comp (LinearMap.mulRight R (1 : B)) = LinearMap.mulLeft R d :=
    LinearMap.ext fun v => congrArg (fun z => d*z) (mul_one v)
  constructor
  · intro a w
    simpa only [map_one,hL] using h a 1 w
  · intro b w
    simpa only [map_one,hR] using h 1 b w

theorem cechToActualDualSidesTrans51
    (J0 : originalCechOmega51 k R B t ≃ₗ[k] originalCechOmega51 k R C t)
    (J1 : originalCechOmega51 k R C t ≃ₗ[k] V) (L T : A → Module.End k V)
    (h0 : CechRecordSideChange51 t β δ J0)
    (h1 : CechToActualDualSides51 t δ J1 L T) :
    CechToActualDualSides51 t β (J0.trans J1) L T :=
  ⟨fun a w => (congrArg J1 (h0.left a w)).trans (h1.left a (J0 w)),
    fun a w => (congrArg J1 (h0.right a w)).trans (h1.right a (J0 w))⟩
end GenericSides

section OriginalRecord
variable {k R B Λ D V : Type u} [Field k] [CommRing R] [Algebra k R]
    [Ring B] [Algebra R B] [Algebra k B] [Ring Λ] [Algebra k Λ]
    [Ring D] [Algebra k D] [AddCommGroup V] [Module k V]
    (W : HAdjoin.Data k Λ) (P : Pack k W.words.fragment.H0)
    (β : B ≃ₐ[k] W.words.fragment.H0) (t : R)
    (s : OriginalCoefficientAtCech51 (k:=k) (R:=R) (B:=B) (Λ:=Λ) W P β t D)
    (J : originalCechOmega51 k R B t ≃ₗ[k] V)
    (L T : W.words.fragment.H0 → Module.End k V)
    (h : CechToActualDualSides51 t β J L T)

-- The same central quotient, via the same old geometric coefficient;
-- this proof does not assume that an arbitrary equivalence is bimodule-linear.
set_option maxRecDepth 6500 in
def actualCoefficientEndAfterRead51 : bothEnd51 k L T ≃ₐ[k] Subalgebra.center k D := by
  let Lo := fun a => cechDualAct51 k R B t (LinearMap.mulRight R (β.symm a))
  let To := fun a => cechDualAct51 k R B t (LinearMap.mulLeft R (β.symm a))
  have hl (a : W.words.fragment.H0) (w : Omega k P.R) :
      s.coefficient (P.chart.actions.left a w) = Lo a (s.coefficient w) := by
    obtain ⟨z,rfl⟩ := s.geometric.e.surjective w
    exact (congrArg s.coefficient (s.geometric.left a z).symm).trans (s.left a z)
  have hr (a : W.words.fragment.H0) (w : Omega k P.R) :
      s.coefficient (P.chart.actions.right w a) = To a (s.coefficient w) := by
    obtain ⟨z,rfl⟩ := s.geometric.e.surjective w
    exact (congrArg s.coefficient (s.geometric.right z a).symm).trans (s.right z a)
  let eo := endOnIntrinsic51 P.chart s.coefficient Lo To hl hr
  let en := endOnIntrinsic51 P.chart (s.coefficient.trans J) L T
    (fun a w => (congrArg J (hl a w)).trans (h.left a (s.coefficient w)))
    (fun a w => (congrArg J (hr a w)).trans (h.right a (s.coefficient w)))
  exact (en.trans eo.symm).trans s.endRing

-- Exactly the original unit and evaluation formula, not a new normalization.
set_option maxRecDepth 6500 in
def actualCoefficientNormalizationAfterRead51 :=
  moveUniqueCechNormalization51 (A:=W.words.fragment.H0) (H:=COS.H (full W) (-1))
    (L:=(Subring.center D)ˣ) J
    (fun a x => multiply ((fullH0 W).symm a) x rfl)
    (fun x a => multiply x ((fullH0 W).symm a) rfl)
    (fun a v => cechDualAct51 k R B t (LinearMap.mulRight R (β.symm a)) v)
    (fun a v => cechDualAct51 k R B t (LinearMap.mulLeft R (β.symm a)) v)
    (fun a v => L a v) (fun a v => T a v)
    (fun c x => s.coefficient ((Subring.centerCongr s.reduced.toRingEquiv
      (c : Subring.center D)) • s.geometric.e x))
    h.left h.right s.normalization

include h in
theorem actualCoefficientOddSidesAfterRead51 :
    (∀ (a : W.words.fragment.H0) (x : COS.H (full W) (-1)),
      J (s.coefficient (s.geometric.e (multiply ((fullH0 W).symm a) x rfl))) =
        L a (J (s.coefficient (s.geometric.e x)))) ∧
    (∀ (x : COS.H (full W) (-1)) (b : W.words.fragment.H0),
      J (s.coefficient (s.geometric.e (multiply x ((fullH0 W).symm b) rfl))) =
        T b (J (s.coefficient (s.geometric.e x)))) :=
  ⟨fun a x => (congrArg J (s.left a x)).trans
      (h.left a (s.coefficient (s.geometric.e x))),
    fun x b => (congrArg J (s.right x b)).trans
      (h.right b (s.coefficient (s.geometric.e x)))⟩

include s J in
theorem actualCoefficientFiniteAfterRead51 (hf : Module.Finite k W.words.fragment.H0) :
    Subsingleton D ∧ Subsingleton (COS.H (full W) (-1)) ∧ Subsingleton V := by
  obtain ⟨hd,hx,hv⟩ := s.finite_case hf
  exact ⟨hd,hx,⟨fun v w => J.symm.injective (@Subsingleton.elim _ hv _ _)⟩⟩

#print axioms cechToActualDualSidesOfSandwich51
#print axioms cechToActualDualSidesTrans51
#print axioms actualCoefficientEndAfterRead51
#print axioms actualCoefficientNormalizationAfterRead51
#print axioms actualCoefficientOddSidesAfterRead51
#print axioms actualCoefficientFiniteAfterRead51
end OriginalRecord
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
