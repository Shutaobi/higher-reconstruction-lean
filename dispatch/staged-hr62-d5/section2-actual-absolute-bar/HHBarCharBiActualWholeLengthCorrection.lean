import HigherReconstruction.HHBarCharBiActualTopResidualFromPrior
import HigherReconstruction.HHBarCharBiActualTopEnvelopePrimitiveLift

/-! Correct the old whole-bar cochain across one original length step.
Only the matching balanced lift of the genuine top primitive is supplied;
the correction is on the whole bar and vanishes on the preceding bound. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalRight DiagonalOrdinary DiagonalWeights
  DiagonalEnriched FormalDiagonalHessian

universe u v
variable {k : Type u} [Field k] {A I : Type v} [Fintype I] {g : A → ℤ}
variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k} (F : Frame D B)
variable {b : I → P k I} (α : Morphism (RingHom.id k) B (ordinaryAlgebra b))
variable (hi : ∀ q, Function.Injective (α.f.app q)) (N : ModuleR (enveloped α hi).source)

private def pullActualTopCochain (n : ℕ) {m : ℤ}
    (h : (maps (actualTopEnvelopeModule F α hi n) N).X m) :
    (maps (F.bi.asModule α hi) N).X m :=
  ⟨fun X q t e => (h.val X q t e).comp (actualTopLengthRead D n q), by
    intro X Y q r s t m' a b c e v x
    cases X
    cases Y
    change h.val () s m' ⟨c⟩
        (actualTopLengthRead D n s ((F.bi.asModule α hi).act (X:=()) (Y:=()) q r s a v x)) =
      N.act (X:=()) (Y:=()) t r m' e v (h.val () q t ⟨b⟩ (actualTopLengthRead D n q x))
    rw [actualTopLengthRead_envelopeAction F α hi n a v x]
    have hr : Respects h.val := h.property
    exact @hr () () q r s t m' a b c e v (actualTopLengthRead D n q x)⟩

private theorem pullActualTopCochain_d_onLength (n : ℕ) (m : ℤ)
    (h : (maps (actualTopEnvelopeModule F α hi n) N).X m)
    (q t : ℤ) (e : (m+1)+q=t) (x : (bar D).X q)
    (hx : x.val ∈ upperWords k A (n+2)) :
    ((maps (F.bi.asModule α hi) N).d m (pullActualTopCochain F α hi N n h)).val () q t ⟨e⟩ x =
      ((maps (actualTopEnvelopeModule F α hi n) N).d m h).val () q t ⟨e⟩
        (actualTopLengthRead D n q x) := by
  have ht : t=m+q+1 := by omega
  subst t
  let z := actualTopLengthRead D n q x
  let v := (N.c ()).d (m+q) (h.val () q (m+q) ⟨rfl⟩ z)
  have hd : actualTopLengthRead D n (q+1) ((bar D).d q x) = (actualTopLengthComplex D n).d q z :=
    actualLengthStepTopRead_d D n q ⟨x,hx⟩
  calc
    _ = v - twist m (h.val () (q+1) (m+q+1) ⟨by omega⟩
          (actualTopLengthRead D n (q+1) ((bar D).d q x))) :=
      maps_d (pullActualTopCochain F α hi N n h) () (rfl : m+q=m+q) x
    _ = v - twist m (h.val () (q+1) (m+q+1) ⟨by omega⟩
          ((actualTopLengthComplex D n).d q z)) :=
      congrArg (fun w : (actualTopLengthComplex D n).X (q+1) =>
        v - twist m (h.val () (q+1) (m+q+1) ⟨by omega⟩ w)) hd
    _ = _ := (maps_d h () (rfl : m+q=m+q) z).symm

theorem actualWholeBarCochain_correctLength (n : ℕ) (m : ℤ)
    (f : (maps (F.bi.asModule α hi) N).X (m+1))
    (closed : (maps (F.bi.asModule α hi) N).d (m+1) f=0)
    (acyclic : Acyclic (N.c ())) (h : (maps (F.bi.asModule α hi) N).X m)
    (prior : ∀ (q t : ℤ) (e : (m+1)+q=t) (x : (bar D).X q),
      x.val ∈ upperWords k A (n+1) →
        f.val () q t ⟨e⟩ x = ((maps (F.bi.asModule α hi) N).d m h).val () q t ⟨e⟩ x)
    (hTop : (maps (actualTopEnvelopeModule F α hi n) N).X m)
    (reads : ∀ (q t : ℤ) (e : m+q=t) (w : (actualMiddleComplex D n).X q),
      restrictActualTopEnvelopeCochain F α hi N n e hTop w =
        actualTopRestrictedPrimitive F α hi N n (show (m+1)+q=t+1 by omega)
          (actualTopFromBarCochain F α hi N n (f-(maps (F.bi.asModule α hi) N).d m h)) w) :
    ∃ h' : (maps (F.bi.asModule α hi) N).X m,
      (∀ (q t : ℤ) (e : m+q=t) (x : (bar D).X q), x.val ∈ upperWords k A (n+1) →
        h'.val () q t ⟨e⟩ x = h.val () q t ⟨e⟩ x) ∧
      (∀ (q t : ℤ) (e : (m+1)+q=t) (x : (bar D).X q), x.val ∈ upperWords k A (n+2) →
        ((maps (F.bi.asModule α hi) N).d m h').val () q t ⟨e⟩ x = f.val () q t ⟨e⟩ x) := by
  let ρ := f-(maps (F.bi.asModule α hi) N).d m h
  let top := actualTopFromBarCochain F α hi N n ρ
  have hTopClosed : (maps (actualTopEnvelopeModule F α hi n) N).d (m+1) top = 0 :=
    actualTopResidual_from_prior_closed F α hi N n m f closed h prior
  have hb : (maps (actualTopEnvelopeModule F α hi n) N).d m hTop = top :=
    actualTopEnvelopeBoundary_of_primitiveLift F α hi N n m top hTopClosed acyclic hTop reads
  let c := pullActualTopCochain F α hi N n hTop
  refine ⟨h+c,?_,?_⟩
  · intro q t e x hx
    have hz : actualTopLengthRead D n q x = 0 := by
      apply Subtype.ext
      exact lengthPick_lower_zero (n:=n) hx
    change h.val () q t ⟨e⟩ x + hTop.val () q t ⟨e⟩ (actualTopLengthRead D n q x) =
      h.val () q t ⟨e⟩ x
    rw [hz,map_zero,add_zero]
  · intro q t e x hx
    let R : ↥(algebraicBarLength D n q) →ₗ[k] (N.c ()).X t :=
      (ρ.val () q t ⟨e⟩).comp (algebraicBarLength D n q).subtype
    have hR : ∀ z : algebraicBarLength D n q, z.val.val ∈ upperWords k A (n+1) → R z=0 := by
      intro z hz
      change f.val () q t ⟨e⟩ z.val -
        ((maps (F.bi.asModule α hi) N).d m h).val () q t ⟨e⟩ z.val = 0
      exact sub_eq_zero.mpr (prior q t e z.val hz)
    have hFactor : ρ.val () q t ⟨e⟩ x = top.val () q t ⟨e⟩ (actualTopLengthRead D n q x) :=
      actualLengthStepResidual_factor D n q R hR ⟨x,hx⟩
    have hCorrection : ((maps (F.bi.asModule α hi) N).d m c).val () q t ⟨e⟩ x = ρ.val () q t ⟨e⟩ x :=
      (pullActualTopCochain_d_onLength F α hi N n m hTop q t e x hx).trans
        ((congrArg (fun z : (maps (actualTopEnvelopeModule F α hi n) N).X (m+1) =>
            z.val () q t ⟨e⟩ (actualTopLengthRead D n q x)) hb).trans hFactor.symm)
    calc
      _ = ((maps (F.bi.asModule α hi) N).d m h).val () q t ⟨e⟩ x +
          ((maps (F.bi.asModule α hi) N).d m c).val () q t ⟨e⟩ x :=
        congrArg (fun z : (maps (F.bi.asModule α hi) N).X (m+1) => z.val () q t ⟨e⟩ x)
          (map_add ((maps (F.bi.asModule α hi) N).d m) h c)
      _ = ((maps (F.bi.asModule α hi) N).d m h).val () q t ⟨e⟩ x +
          ρ.val () q t ⟨e⟩ x :=
        congrArg (((maps (F.bi.asModule α hi) N).d m h).val () q t ⟨e⟩ x + ·) hCorrection
      _ = _ := by
        change ((maps (F.bi.asModule α hi) N).d m h).val () q t ⟨e⟩ x +
          (f.val () q t ⟨e⟩ x - ((maps (F.bi.asModule α hi) N).d m h).val () q t ⟨e⟩ x) = _
        abel

#print axioms actualWholeBarCochain_correctLength
end HigherReconstruction.Characteristic.DiagonalBar
