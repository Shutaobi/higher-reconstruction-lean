import HigherReconstruction.HHLinearComparison
import HigherReconstruction.HHBarSimple

/-!
# k-linear evaluated bar comparison and the dimensions in Eq. (4.2)

The only external identification is from the normalized Q-bar cohomology
to Ext. We retain its linear structure, prove compatibility with the
pullback on actual named quotients, and hence transport finiteness and
dimensions, not just vanishing. All HH / BarH aliases below use the actual
degree p: the underlying three-term slice starts at p-1.
-/
namespace HigherReconstruction.HHArityCone
open BarTriangular HHBarMap
noncomputable section
variable {k A B R S T V E : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup V] [Module k V] [AddCommGroup E] [Module k E]
  (U : RightAct k R S) (W : RightAct k R T) (M : Model k A R)

def linearEvaluated : LinearSystem k where
  V p := ↥(barCochains k S T M.g M.u p)
  d := barD U W M
  sq := barD_sq U W M

def linearEvalChain : (linearBar M (homActions U W)).Hom (linearEvaluated U W M) where
  app p := (evalIso M.g M.u p).toLinearMap
  comm p x := (eval_d U W M p x).symm

abbrev HH (D : Actions k R V) (p : ℤ) := (linearBar M D).H (p-1)
abbrev BarH (p : ℤ) := (linearEvaluated U W M).H (p-1)

def linearEvalH (p : ℤ) : HH M (homActions U W) p ≃ₗ[k] BarH U W M p :=
  (linearEvalChain U W M).comparison (p-1)
    (componentwise_bijective (evalChain U W M) (fun q =>
      (evalIso (k:=k) (S:=S) (T:=T) M.g M.u q).bijective) (p-1))

theorem forget_evalH (p : ℤ) (x : HH M (homActions U W) p) :
    (linearEvaluated U W M).forgetH (p-1) (linearEvalH U W M p x) =
      evalH U W M (p-1) ((linearBar M (homActions U W)).forgetH (p-1) x) := rfl

variable {M} {N : Model k B R} (t : Transition M N)

def linearEvaluatedPull : (linearEvaluated U W N).Hom (linearEvaluated U W M) where
  app p := barPull M (N:=N) t.grade t.strict p
  comm p ψ := (barPull_chain U W M N t.grade t.strict t.id0 t.amap p ψ).symm

theorem linearEval_natural (p : ℤ) (x : HH N (homActions U W) p) :
    (linearEvaluatedPull U W t).onH (p-1) (linearEvalH U W N p x) =
      linearEvalH U W M p ((t.linearPullback (homActions U W)).onH (p-1) x) :=
  evalH_natural U W t (p-1) x

variable (minimal : M.d₁ = 0)
  (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))

def eq42Linear (minimal : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (p : ℤ) (resolution : BarH U W N p ≃ₗ[k] E) :
    HH M (homActions U W) p ≃ₗ[k] E :=
  (t.linearComparison (homActions U W) minimal (unaryQuasi t minimal qi) (p-1)).symm.trans
    ((linearEvalH U W N p).trans resolution)

theorem eq42Linear_pull (p : ℤ) (resolution : BarH U W N p ≃ₗ[k] E)
    (x : HH N (homActions U W) p) :
    eq42Linear U W t minimal qi p resolution ((t.linearPullback (homActions U W)).onH (p-1) x) =
      resolution (linearEvalH U W N p x) := by
  let e := t.linearComparison (homActions U W) minimal (unaryQuasi t minimal qi) (p-1)
  change resolution (linearEvalH U W N p (e.symm (e x))) = _
  rw [e.symm_apply_apply]

theorem eq42Linear_agrees (p : ℤ) (resolution : BarH U W N p ≃ₗ[k] E)
    (x : HH M (homActions U W) p) :
    eq42Linear U W t minimal qi p resolution x =
      eq42 U W t minimal qi (p-1) resolution.toEquiv x := by
  obtain ⟨y,rfl⟩ := (t.linearComparison (homActions U W) minimal
    (unaryQuasi t minimal qi) (p-1)).surjective x
  exact (eq42Linear_pull U W t minimal qi p resolution y).trans
    (eq42_pull U W t minimal qi (p-1) resolution.toEquiv y).symm

include minimal qi in
theorem eq42_finite [Module.Finite k E] (p : ℤ) (resolution : BarH U W N p ≃ₗ[k] E) :
    Module.Finite k (HH M (homActions U W) p) :=
  Module.Finite.equiv (eq42Linear U W t minimal qi p resolution).symm

include minimal qi in
theorem eq42_finrank (p : ℤ) (resolution : BarH U W N p ≃ₗ[k] E) :
    Module.finrank k (HH M (homActions U W) p) = Module.finrank k E :=
  (eq42Linear U W t minimal qi p resolution).finrank_eq

end
end HigherReconstruction.HHArityCone
