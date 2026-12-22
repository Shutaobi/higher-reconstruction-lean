import HigherReconstruction.HHLinearNormal
import HigherReconstruction.HHBarResolved

/-!
# The resolution-independent comparison (4.2), k-linearly

The two changes of resolution below use pullback by actual chain lifts.
Their independence and composition follow from the homotopies in
HHBarIndependence. The k-linearity is inherited from the same cochain
maps on the linear quotient, not from a dimension comparison.
-/
namespace HigherReconstruction.HHArityCone
open HHBarMap
noncomputable section
universe u
variable {k A B R Q S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
    [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
    {M : Model k A R} {N : Model k B R} {P : DGSide N Q} {U : RightAct k R S}
    (D E : Resolution P U) (W : RightAct k R T)

def linearResolved : LinearSystem k where
  V p := ↥(resolvedCochains D W p)
  d := resolvedD D W
  sq := resolvedD_sq D W

/-- The conventional grading index, not the beginning of the slice. -/
abbrev ResolvedH (p : ℤ) := (linearResolved D W).H (p-1)

def liftLinear {D E : Resolution P U} (f : D.Lift E) :
    (linearResolved E W).Hom (linearResolved D W) where
  app := f.pull W
  comm := f.pull_comm W

def transitionLinear (p : ℤ) : ResolvedH D W p ≃ₗ[k] ResolvedH E W p :=
  (liftLinear W (Resolution.compare E D)).comparison (p-1)
    (D.transition E W (p-1)).bijective

theorem transitionLinear_apply (p : ℤ) (f : E.Lift D) (x : ResolvedH D W p) :
    transitionLinear D E W p x = (liftLinear W f).onH (p-1) x :=
  D.transition_apply E W (p-1) f x

theorem transitionLinear_comp (F : Resolution P U) (p : ℤ) (x : ResolvedH D W p) :
    transitionLinear E F W p (transitionLinear D E W p x) = transitionLinear D F W p x :=
  D.transition_comp E W F (p-1) x

theorem transitionLinear_id (p : ℤ) (x : ResolvedH D W p) :
    transitionLinear D D W p x = x := D.transition_id W (p-1) x

variable (P U) in
def linearNormalResolvedChain :
    (linearNormal P U W).Hom (linearResolved (normalResolution P U) W) where
  app _ := LinearMap.id
  comm p x := Subtype.ext (normalHomD_formula P U W p x)

variable (P U) in
def linearNormalResolvedH (p : ℤ) :
    NormalH P U W p ≃ₗ[k] ResolvedH (normalResolution P U) W p :=
  (linearNormalResolvedChain P U W).comparison (p-1)
    (normalResolvedH P U W (p-1)).bijective

def normalToResolved (p : ℤ) :
    NormalH P U W p ≃ₗ[k] ResolvedH D W p :=
  (linearNormalResolvedH P U W p).trans (transitionLinear (normalResolution P U) D W p)

theorem normalToResolved_change (p : ℤ) (x : NormalH P U W p) :
    transitionLinear D E W p (normalToResolved D W p x) = normalToResolved E W p x :=
  transitionLinear_comp (normalResolution P U) D W E p (linearNormalResolvedH P U W p x)

variable (t : Transition M N) (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))

def eq42ExtLinear (hm : M.d₁ = 0) (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (p : ℤ) : HH M (homActions U W) p ≃ₗ[k] ResolvedH D W p :=
  (eq42LinearNormal P U W t hm qi p).trans (normalToResolved D W p)

include hm qi in
theorem eq42ExtLinear_change (p : ℤ) (x : HH M (homActions U W) p) :
    transitionLinear D E W p (eq42ExtLinear D W t hm qi p x) = eq42ExtLinear E W t hm qi p x :=
  normalToResolved_change D E W p (eq42LinearNormal P U W t hm qi p x)

include hm qi in
theorem eq42ExtLinear_pull (p : ℤ) (f : D.Lift (normalResolution P U))
    (x : HH N (homActions U W) p) :
    eq42ExtLinear D W t hm qi p ((t.linearPullback (homActions U W)).onH (p-1) x) =
      (liftLinear W f).onH (p-1) (linearNormalResolvedH P U W p
        (barToNormal P U W p (linearEvalH U W N p x))) := by
  rw [eq42ExtLinear, LinearEquiv.trans_apply, eq42LinearNormal_pull]
  exact transitionLinear_apply (normalResolution P U) D W p f _

include hm qi in
theorem eq42ExtLinear_finrank (p : ℤ) :
    Module.finrank k (HH M (homActions U W) p) = Module.finrank k (ResolvedH D W p) :=
  (eq42ExtLinear D W t hm qi p).finrank_eq

end
end HigherReconstruction.HHArityCone
