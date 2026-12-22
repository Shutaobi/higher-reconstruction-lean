import HigherReconstruction.HHBarCharBiActualTopEnvelopeRestriction
import HigherReconstruction.DiagonalGroundContraction

/-! A primitive of the original middle restriction of a closed top
cochain into an acyclic target. No enveloping-linearity of the field
contraction, and no existence of an extension, is assumed. -/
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

def actualTopRestrictedPrimitive (n : ℕ) {p q t : ℤ} (e : p+q=t+1)
    (f : (maps (actualTopEnvelopeModule F α hi n) N).X p) :
    (actualMiddleComplex D n).X q →ₗ[k] (N.c ()).X t :=
  (DiagonalDGA.Ground.primitive (N.c ()) t).comp
    (restrictActualTopEnvelopeCochain F α hi N n e f)

theorem actualTopRestrictedPrimitive_commutator (n : ℕ) {p q t : ℤ} (e : p+q=t+1)
    (f : (maps (actualTopEnvelopeModule F α hi n) N).X p)
    (closed : (maps (actualTopEnvelopeModule F α hi n) N).d p f = 0)
    (acyclic : Acyclic (N.c ())) (w : (actualMiddleComplex D n).X q) :
    (N.c ()).d t (actualTopRestrictedPrimitive F α hi N n e f w) -
      twist (p-1) (actualTopRestrictedPrimitive F α hi N n (q:=q+1) (t:=t+1) (by omega)
        f ((actualMiddleComplex D n).d q w)) =
      restrictActualTopEnvelopeCochain F α hi N n e f w := by
  let C := N.c ()
  let x : C.X (t+1) := restrictActualTopEnvelopeCochain F α hi N n e f w
  let y : C.X (t+1+1) := restrictActualTopEnvelopeCochain F α hi N n
    (show p+(q+1)=t+1+1 by omega) f ((actualMiddleComplex D n).d q w)
  have h := restrictActualTopEnvelopeCochain_commutator F α hi N n e f w
  rw [closed] at h
  change (0 : C.X (t+1+1)) = C.d (t+1) x - twist p y at h
  have hx : C.d (t+1) x = twist p y := sub_eq_zero.mp h.symm
  have hc := DiagonalDGA.Ground.contract C acyclic t x
  rw [hx,twist_map] at hc
  have hs : koszulSign k (p-1) = -koszulSign k p := by
    rw [← neg_neg (koszulSign k (p-1)),neg_sign,sub_add_cancel]
  have ht (z : C.X (t+1)) : twist (p-1) z = -twist p z := by
    rw [twist_as_sign (k:=k),twist_as_sign (k:=k),hs,neg_smul]
  change C.d t (DiagonalDGA.Ground.primitive C t x) -
    twist (p-1) (DiagonalDGA.Ground.primitive C (t+1) y) = x
  rw [ht,sub_neg_eq_add]
  exact hc

#print axioms actualTopRestrictedPrimitive
#print axioms actualTopRestrictedPrimitive_commutator
end HigherReconstruction.Characteristic.DiagonalBar
