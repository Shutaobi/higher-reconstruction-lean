import HigherReconstruction.HHBarIndependence

/-!
# §4, Eq. (4.2), with the independent K-projective model of Ext

D is any graded right-Q resolution with K-projective source and a
specified augmentation quasi-isomorphism to S. The resulting comparison
uses actual pullback by a lift of the augmentation; all lifts agree on
cohomology. No equivalence to Ext is a parameter.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable {B : Type u} {E : Model k B R} (D : Resolution P U) (W : RightAct k R T)
  (t : Transition E M) (minimal : E.d₁ = 0)
  (qi : Function.Bijective (Unary.onH (E.d₁_unary M t.amap)))

/-- As everywhere in the arity argument, H p has degree p+1. -/
noncomputable def eq42Resolved (minimal : E.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (E.d₁_unary M t.amap))) (p : ℤ) :
    (bar E (homActions U W)).H p ≃+ (resolvedSystem D W).H p :=
  (eq42Normal P U W t minimal qi p).trans
    ((normalResolvedH P U W p).trans ((normalResolution P U).transition D W p))

include minimal qi in
theorem eq42Resolved_apply (p : ℤ) (f : D.Lift (normalResolution P U))
    (x : (bar E (homActions U W)).H p) :
    eq42Resolved D W t minimal qi p x =
      (f.pullChain W).onH p (normalResolvedH P U W p (eq42Normal P U W t minimal qi p x)) :=
  Resolution.transition_apply _ D W p f _

include minimal qi in
theorem eq42Resolved_pull (p : ℤ) (f : D.Lift (normalResolution P U))
    (x : (bar M (homActions U W)).H p) :
    eq42Resolved D W t minimal qi p ((t.pullback (homActions U W)).onH p x) =
      (f.pullChain W).onH p (normalResolvedH P U W p
        ((normalFreeH P U W p).symm (signedH P U W p (evalH U W M p x)))) := by
  rw [eq42Resolved_apply D W t minimal qi p f,eq42Normal_pull]

include minimal qi in
theorem eq42Resolved_change (D' : Resolution P U) (p : ℤ)
    (x : (bar E (homActions U W)).H p) :
    D.transition D' W p (eq42Resolved D W t minimal qi p x) =
      eq42Resolved D' W t minimal qi p x :=
  Resolution.transition_comp (normalResolution P U) D W D' p _

/-- Conventional cohomological argument r. No free choice of Ext group
or map on H occurs in the statement. -/
noncomputable def eq42Ext (minimal : E.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (E.d₁_unary M t.amap))) (r : ℤ) :
    (bar E (homActions U W)).H (r-1) ≃+ resolvedExt D W r :=
  eq42Resolved D W t minimal qi (r-1)

#print axioms eq42Resolved
#print axioms eq42Resolved_pull
#print axioms eq42Resolved_change
#print axioms eq42Ext
end HigherReconstruction.HHBarMap

