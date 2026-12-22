import HigherReconstruction.PeifferActualNodeBoothBoundedCutHomogeneous31
import HigherReconstruction.DiagonalBRTVBoundedHom

/-! The original right-e restriction commutes with the literal signed
Hom differential. This calculation does not use composition of cut
arrows, an enhanced localization, or a choice of primitive. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open Characteristic.K.HExt.Polar.BRTV FiniteQuotient.Corner
universe u

private def nativeRightDeltaCast31 {Λ : Type u} [Ring Λ] (E : NativeRightCochain31 Λ)
    {i j : ℤ} (h : i = j) : E.X i →ₗ[Λᵐᵒᵖ] E.X j := by
  subst j
  exact LinearMap.id

private theorem nativeRightDeltaPostIndex31 (i q : ℤ) :
    BoundedCoh.target i q + 1 = BoundedCoh.target i (q+1) := by
  simp only [BoundedCoh.target_eq, Int.add_assoc]

private theorem nativeRightDeltaPreIndex31 (i q : ℤ) :
    BoundedCoh.target (i+1) q = BoundedCoh.target i (q+1) := by
  simp only [BoundedCoh.target_eq]
  omega

/-- The signed commutator uses only addition and subtraction of right-linear maps:
even degrees subtract the preterm, and odd degrees add it. -/
def nativeRightHomogeneousDelta31 {Λ : Type u} [Ring Λ]
    {D E : NativeRightCochain31 Λ} (q : ℤ) (f : NativeRightHomogeneous31 D E q) :
    NativeRightHomogeneous31 D E (q+1) :=
  fun i =>
    let post := (nativeRightDeltaCast31 E (nativeRightDeltaPostIndex31 i q)).comp
      ((E.d (BoundedCoh.target i q)).comp (f i))
    let pre := (nativeRightDeltaCast31 E (nativeRightDeltaPreIndex31 i q)).comp
      ((f (i+1)).comp (D.d i))
    if q % 2 = 0 then post - pre else post + pre

variable (k : Type u) [Field k] [NeZero (2:k)]

private theorem actualNodeBoothBoundedCut_deltaCast_val31
    {E : ActualNodeBoothNativeRightCochain31 k} {loE hiE i j : ℤ}
    (fe : ∀ n : ℤ, Module.Finite (ActualNodeBoothRightRegular31 k) (E.X n))
    (se : ∀ n : ℤ, n < loE ∨ hiE < n → Subsingleton (E.X n)) (h : i = j)
    (x : (actualNodeBoothNativeRightBoundedCut31 k E loE hiE fe se).cochain.X i) :
    ((BoundedCoh.castComponent (actualNodeBoothNativeRightBoundedCut31 k E loE hiE fe se) h) x).val =
      nativeRightDeltaCast31 E h x.val := by
  subst j
  rfl

theorem actualNodeBoothBoundedCutHomogeneous_delta31
    {D E : ActualNodeBoothNativeRightCochain31 k} {loD hiD loE hiE : ℤ}
    (fd : ∀ n : ℤ, Module.Finite (ActualNodeBoothRightRegular31 k) (D.X n))
    (sd : ∀ n : ℤ, n < loD ∨ hiD < n → Subsingleton (D.X n))
    (fe : ∀ n : ℤ, Module.Finite (ActualNodeBoothRightRegular31 k) (E.X n))
    (se : ∀ n : ℤ, n < loE ∨ hiE < n → Subsingleton (E.X n))
    (q : ℤ) (f : NativeRightHomogeneous31 D E q) :
    actualNodeBoothBoundedCutHomogeneous31 k fd sd fe se (q+1) (nativeRightHomogeneousDelta31 q f) =
      BoundedCoh.delta q (actualNodeBoothBoundedCutHomogeneous31 k fd sd fe se q f) := by
  let A := actualNodeBoothNativeRightBoundedCut31 k D loD hiD fd sd
  let B := actualNodeBoothNativeRightBoundedCut31 k E loE hiE fe se
  let fcut : BoundedCoh.Homogeneous A B q :=
    actualNodeBoothBoundedCutHomogeneous31 k fd sd fe se q f
  funext i
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let hp := nativeRightDeltaPostIndex31 i q
  let hr := nativeRightDeltaPreIndex31 i q
  let a : B.cochain.X (BoundedCoh.target i (q+1)) :=
    (BoundedCoh.castComponent B hp) (B.cochain.d (BoundedCoh.target i q) (fcut i x))
  let b : B.cochain.X (BoundedCoh.target i (q+1)) :=
    (BoundedCoh.castComponent B hr) (fcut (i+1) (A.cochain.d i x))
  let post := nativeRightDeltaCast31 E hp (E.d (BoundedCoh.target i q) (f i x.val))
  let pre := nativeRightDeltaCast31 E hr (f (i+1) (D.d i x.val))
  have hf : (fcut i x).val = f i x.val :=
    actualNodeBoothBoundedCutHomogeneous_val31 k fd sd fe se q f i x
  have hd : (A.cochain.d i x).val = D.d i x.val :=
    actualNodeBoothNativeRightBoundedCut_d_val31 k D loD hiD fd sd i x
  have ha : a.val = post :=
    (actualNodeBoothBoundedCut_deltaCast_val31 k fe se hp _).trans
      (congrArg (nativeRightDeltaCast31 E hp)
        ((actualNodeBoothNativeRightBoundedCut_d_val31 k E loE hiE fe se
          (BoundedCoh.target i q) (fcut i x)).trans (congrArg (E.d (BoundedCoh.target i q)) hf)))
  have hb : b.val = pre :=
    (actualNodeBoothBoundedCut_deltaCast_val31 k fe se hr _).trans
      (congrArg (nativeRightDeltaCast31 E hr)
        ((actualNodeBoothBoundedCutHomogeneous_val31 k fd sd fe se q f (i+1)
          (A.cochain.d i x)).trans (congrArg (f (i+1)) hd)))
  have hc := actualNodeBoothBoundedCutHomogeneous_val31 k fd sd fe se (q+1)
    (nativeRightHomogeneousDelta31 q f) i x
  change (actualNodeBoothBoundedCutHomogeneous31 k fd sd fe se (q+1)
      (nativeRightHomogeneousDelta31 q f) i x).val =
    (a - (if q % 2 = 0 then (1 : (ground k).R) else -1) • b).val
  rw [hc]
  by_cases hEven : q % 2 = 0
  · simp only [nativeRightHomogeneousDelta31, if_pos hEven, LinearMap.sub_apply,
      LinearMap.comp_apply, one_smul]
    change post - pre = a.val - b.val
    rw [ha, hb]
  · simp only [nativeRightHomogeneousDelta31, if_neg hEven, LinearMap.add_apply,
      LinearMap.comp_apply, neg_smul, one_smul, sub_neg_eq_add]
    change post + pre = a.val + b.val
    rw [ha, hb]

#print axioms nativeRightHomogeneousDelta31
#print axioms actualNodeBoothBoundedCut_deltaCast_val31
#print axioms actualNodeBoothBoundedCutHomogeneous_delta31
end HigherReconstruction.ResidueDual.Node
end
