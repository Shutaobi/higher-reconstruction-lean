import HigherReconstruction.HHBarCharBiActualLengthStepDifferentialFactor

/-! A real whole-bar residual whose boundary equation is solved on the
previous length bound gives a closed cochain on the actual top module. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalRight DiagonalOrdinary DiagonalWeights
  DiagonalEnriched FormalDiagonalHessian

universe u v
variable {k : Type u} {A I : Type v} [Field k] [Fintype I] {g : A → ℤ}
variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k} (F : Frame D B)
variable {b : I → P k I} (α : Morphism (RingHom.id k) B (ordinaryAlgebra b))
variable (hi : ∀ q, Function.Injective (α.f.app q)) (N : ModuleR (enveloped α hi).source)

def actualTopFromBarCochain (n : ℕ) {p : ℤ}
    (f : (maps (F.bi.asModule α hi) N).X p) :
    (maps (actualTopEnvelopeModule F α hi n) N).X p :=
  ⟨fun X q t e => (f.val X q t e).comp (actualTopLengthIncl D n q), by
    intro X Y q r s t m a b c e v z
    cases X
    cases Y
    change f.val () s m ⟨c⟩
        (actualTopLengthIncl D n s (actualTopEnvelopeAct F α hi n a v z)) =
      N.act (X:=()) (Y:=()) t r m e v (f.val () q t ⟨b⟩ (actualTopLengthIncl D n q z))
    rw [actualTopEnvelopeAct_incl]
    exact (show Respects f.val from f.property) a b c e v (actualTopLengthIncl D n q z)⟩

theorem actualTopFromBarCochain_closed (n : ℕ) {p : ℤ}
    (f : (maps (F.bi.asModule α hi) N).X p)
    (closed : (maps (F.bi.asModule α hi) N).d p f = 0)
    (kills : ∀ (q t : ℤ) (e : p+q=t) (x : (bar D).X q),
      x.val ∈ upperWords k A (n+1) → f.val () q t ⟨e⟩ x=0) :
    (maps (actualTopEnvelopeModule F α hi n) N).d p
      (actualTopFromBarCochain F α hi N n f) = 0 := by
  apply graded_ext
  intro X q t e z
  cases X
  have ht : t=p+q+1 := by omega
  subst t
  let x := actualTopLengthIncl D n q z
  let y := actualTopLengthIncl D n (q+1) ((actualTopLengthComplex D n).d q z)
  have hl : ((bar D).d q x-y).val ∈ upperWords k A (n+1) :=
    actualTopLengthStep_d_defect_previous D n q z
  have hz := kills (q+1) (p+q+1) (by omega) ((bar D).d q x-y) hl
  have hEq : f.val () (q+1) (p+q+1) ⟨by omega⟩ ((bar D).d q x) =
      f.val () (q+1) (p+q+1) ⟨by omega⟩ y :=
    sub_eq_zero.mp ((map_sub (f.val () (q+1) (p+q+1) ⟨by omega⟩) _ _).symm.trans hz)
  have hOld := maps_d f () (rfl : p+q=p+q) x
  rw [closed] at hOld
  change (0 : (N.c ()).X (p+q+1)) =
    (N.c ()).d (p+q) (f.val () q (p+q) ⟨rfl⟩ x) -
      twist p (f.val () (q+1) (p+q+1) ⟨by omega⟩ ((bar D).d q x)) at hOld
  calc
    _ = (N.c ()).d (p+q) (f.val () q (p+q) ⟨rfl⟩ x) -
        twist p (f.val () (q+1) (p+q+1) ⟨by omega⟩ y) :=
      maps_d (actualTopFromBarCochain F α hi N n f) () (rfl : p+q=p+q) z
    _ = _ := by
      rw [← hEq]
      exact hOld.symm

theorem actualTopResidual_from_prior_closed (n : ℕ) (m : ℤ)
    (f : (maps (F.bi.asModule α hi) N).X (m+1))
    (closed : (maps (F.bi.asModule α hi) N).d (m+1) f=0)
    (h : (maps (F.bi.asModule α hi) N).X m)
    (prior : ∀ (q t : ℤ) (e : (m+1)+q=t) (x : (bar D).X q),
      x.val ∈ upperWords k A (n+1) →
        f.val () q t ⟨e⟩ x = ((maps (F.bi.asModule α hi) N).d m h).val () q t ⟨e⟩ x) :
    (maps (actualTopEnvelopeModule F α hi n) N).d (m+1)
      (actualTopFromBarCochain F α hi N n (f-(maps (F.bi.asModule α hi) N).d m h)) = 0 := by
  apply actualTopFromBarCochain_closed
  · rw [map_sub,closed,(maps (F.bi.asModule α hi) N).dd m h,sub_zero]
  · intro q t e x hx
    change f.val () q t ⟨e⟩ x -
      ((maps (F.bi.asModule α hi) N).d m h).val () q t ⟨e⟩ x = 0
    exact sub_eq_zero.mpr (prior q t e x hx)

#print axioms actualTopFromBarCochain
#print axioms actualTopFromBarCochain_closed
#print axioms actualTopResidual_from_prior_closed
end HigherReconstruction.Characteristic.DiagonalBar
