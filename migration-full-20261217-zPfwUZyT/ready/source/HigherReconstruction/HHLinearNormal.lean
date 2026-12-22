import HigherReconstruction.HHLinearEvaluation
import HigherReconstruction.HHBarNormalHom

/-!
# Equation (4.2) on normalized free Q-bar terms, k-linearly

The sign gauge and passage to the quotient by the degenerate chains
are both represented by genuine linear maps of complexes. All public
aliases use the actual cohomological degree p, hence a p−1 slice index.
No derived-category comparison is assumed in this file.
-/
namespace HigherReconstruction.HHArityCone
open BarTriangular HHBarMap
noncomputable section
variable {k A B R S T Q : Type*} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {N : Model k B R} (P : DGSide N Q)
  (U : RightAct k R S) (W : RightAct k R T)

def linearFree : LinearSystem k where
  V p := ↥(freeCochains P W S p)
  d := homD P U W
  sq := homD_square P U W

def linearNormal : LinearSystem k where
  V p := ↥(normalCochains P W S p)
  d := normalHomD P U W
  sq := normalHomD_sq P U W

def signedLinearChain : (linearEvaluated U W N).Hom (linearFree P U W) where
  app p := (signedIso P W S p).toLinearMap
  comm := signedIso_comm P U W

def normalLinearChain : (linearNormal P U W).Hom (linearFree P U W) where
  app p := (normalFreeIso P W S p).toLinearMap
  comm := normalHomD_comm P U W

abbrev FreeH (p : ℤ) := (linearFree P U W).H (p-1)
abbrev NormalH (p : ℤ) := (linearNormal P U W).H (p-1)

def signedLinearH (p : ℤ) : BarH U W N p ≃ₗ[k] FreeH P U W p :=
  (signedLinearChain P U W).comparison (p-1)
    (componentwise_bijective (signedChain P U W)
      (fun q => (signedIso P W S q).bijective) (p-1))

def normalLinearH (p : ℤ) : NormalH P U W p ≃ₗ[k] FreeH P U W p :=
  (normalLinearChain P U W).comparison (p-1)
    (componentwise_bijective (normalFreeChain P U W)
      (fun q => (normalFreeIso P W S q).bijective) (p-1))

def barToNormal (p : ℤ) : BarH U W N p ≃ₗ[k] NormalH P U W p :=
  (signedLinearH P U W p).trans (normalLinearH P U W p).symm

theorem barToNormal_comm (p : ℤ) (x : BarH U W N p) :
    (normalLinearChain P U W).onH (p-1) (barToNormal P U W p x) =
      (signedLinearChain P U W).onH (p-1) x :=
  (normalLinearH P U W p).apply_symm_apply (signedLinearH P U W p x)

def eq42LinearNormal (t : Transition M N) (hm : M.d₁ = 0)
    (hq : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (p : ℤ) :
    HH M (homActions U W) p ≃ₗ[k] NormalH P U W p :=
  eq42Linear U W t hm hq p (barToNormal P U W p)

theorem eq42LinearNormal_pull (t : Transition M N) (hm : M.d₁ = 0)
    (hq : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (p : ℤ) (x : HH N (homActions U W) p) :
    eq42LinearNormal P U W t hm hq p ((t.linearPullback (homActions U W)).onH (p-1) x) =
      barToNormal P U W p (linearEvalH U W N p x) :=
  eq42Linear_pull U W t hm hq p (barToNormal P U W p) x

end
end HigherReconstruction.HHArityCone
