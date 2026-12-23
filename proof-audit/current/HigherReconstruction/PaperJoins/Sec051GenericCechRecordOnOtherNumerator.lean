import HigherReconstruction.PaperJoins.Sec051GenericCechMoveUniqueNormalization

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport
attribute [local instance] cechKModule51
universe u

private theorem readAllCech51 {X Y V : Type u} (e : X → Y) (he : Function.Surjective e)
    (f g : Y → V) (eq : ∀ x, f (e x) = g (e x)) (v : Y) : f v = g v := by
  obtain ⟨x,hx⟩ := he v
  exact ((congrArg f hx.symm).trans (eq x)).trans (congrArg g hx)

variable {k R B C Λ D : Type u} [Field k] [CommRing R] [Algebra k R]
    [Ring B] [Algebra R B] [Algebra k B] [Ring C] [Algebra R C] [Algebra k C]
    [Ring Λ] [Algebra k Λ] [Ring D] [Algebra k D]
    (W : HAdjoin.Data k Λ) (P : Pack k W.words.fragment.H0)
    (β : B ≃ₐ[k] W.words.fragment.H0) (δ : C ≃ₐ[k] W.words.fragment.H0) (t : R)
    (s : OriginalCoefficientAtCech51 (k:=k) (R:=R) (B:=B) (Λ:=Λ) W P β t D)
    (J : originalCechOmega51 k R B t ≃ₗ[k] originalCechOmega51 k R C t)
    (h : CechRecordSideChange51 t β δ J)

include s h

set_option maxRecDepth 6500 in
private def rebaseCechEnd51 :
    bothEnd51 k
      (fun a => cechDualAct51 k R C t (LinearMap.mulRight R (δ.symm a)))
      (fun a => cechDualAct51 k R C t (LinearMap.mulLeft R (δ.symm a))) ≃ₐ[k]
      Subalgebra.center k D := by
  let Lo := fun a => cechDualAct51 k R B t (LinearMap.mulRight R (β.symm a))
  let Ro := fun a => cechDualAct51 k R B t (LinearMap.mulLeft R (β.symm a))
  let Ln := fun a => cechDualAct51 k R C t (LinearMap.mulRight R (δ.symm a))
  let Rn := fun a => cechDualAct51 k R C t (LinearMap.mulLeft R (δ.symm a))
  have hl (a : W.words.fragment.H0) (w : Omega k P.R) :
      s.coefficient (P.chart.actions.left a w) = Lo a (s.coefficient w) :=
    readAllCech51 s.geometric.e s.geometric.e.surjective
      (fun v => s.coefficient (P.chart.actions.left a v)) (fun v => Lo a (s.coefficient v))
      (fun x => (congrArg s.coefficient (s.geometric.left a x).symm).trans (s.left a x)) w
  have hr (a : W.words.fragment.H0) (w : Omega k P.R) :
      s.coefficient (P.chart.actions.right w a) = Ro a (s.coefficient w) :=
    readAllCech51 s.geometric.e s.geometric.e.surjective
      (fun v => s.coefficient (P.chart.actions.right v a)) (fun v => Ro a (s.coefficient v))
      (fun x => (congrArg s.coefficient (s.geometric.right x a).symm).trans (s.right x a)) w
  let e := endOnIntrinsic51 P.chart s.coefficient Lo Ro hl hr
  let f := endOnIntrinsic51 P.chart (s.coefficient.trans J) Ln Rn
    (fun a w => (congrArg J (hl a w)).trans (h.left a (s.coefficient w)))
    (fun a w => (congrArg J (hr a w)).trans (h.right a (s.coefficient w)))
  exact (f.trans e.symm).trans s.endRing

/-- Compute the exact normalization field outside the dependent structure.
All slot types are fixed by the original W. The unit is the old unit in Z(D). -/
private def rebaseCechNormalization51 :=
  moveUniqueCechNormalization51 (A:=W.words.fragment.H0) (H:=COS.H (full W) (-1))
    (L:=(Subring.center D)ˣ) J
    (fun a x => multiply ((fullH0 W).symm a) x rfl)
    (fun x a => multiply x ((fullH0 W).symm a) rfl)
    (fun a v => cechDualAct51 k R B t (LinearMap.mulRight R (β.symm a)) v)
    (fun a v => cechDualAct51 k R B t (LinearMap.mulLeft R (β.symm a)) v)
    (fun a v => cechDualAct51 k R C t (LinearMap.mulRight R (δ.symm a)) v)
    (fun a v => cechDualAct51 k R C t (LinearMap.mulLeft R (δ.symm a)) v)
    (fun c x => s.coefficient ((Subring.centerCongr s.reduced.toRingEquiv
      (c : Subring.center D)) • s.geometric.e x))
    h.left h.right s.normalization

set_option maxRecDepth 6500 in
/-- Free carrier C and marking δ, not a second copy of a concrete dg H⁰.
Every field uses the same J. In particular normalization uses the old
unique unit itself, not a second application of Matlis duality. -/
def rebaseActualCechRecord51
    (sup : (centrePrincipal51 R C t).radical = centreJac51 R C)
    (fr : ∀ (z : LinearMap.ker (balanced W).bd) (n : ℕ) (y : C),
      J (s.coefficient (s.geometric.e (fullHminus W z))) (Loc.layer t C n y) =
      Omega.unwrap (s.geometric.e (fullHminus W z)) (Parameter.slot (k:=k) n (P.chart.q (δ y)))) :
    OriginalCoefficientAtCech51 (k:=k) (R:=R) (B:=C) (Λ:=Λ) W P δ t D where
  support := sup
  geometric := s.geometric
  coefficient := s.coefficient.trans J
  fraction := fr
  left a x := (congrArg J (s.left a x)).trans (h.left a (s.coefficient (s.geometric.e x)))
  right x a := (congrArg J (s.right x a)).trans (h.right a (s.coefficient (s.geometric.e x)))
  reduced := s.reduced
  finite_case hf := by
    obtain ⟨hd,hx,hv⟩ := s.finite_case hf
    exact ⟨hd,hx,⟨fun v w => J.symm.injective (@Subsingleton.elim _ hv _ _)⟩⟩
  endRing := rebaseCechEnd51 W P β δ t s J h
  normalization := rebaseCechNormalization51 W P β δ t s J h

#print axioms rebaseCechNormalization51
#print axioms rebaseCechEnd51
#print axioms rebaseActualCechRecord51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
