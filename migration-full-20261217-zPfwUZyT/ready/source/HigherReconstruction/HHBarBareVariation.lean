import HigherReconstruction.HHBarBareMinimal

/-! # §4: leading term of the variation for simultaneous gauge corrections -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.Back
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
  HigherReconstruction.BarBianchi HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.HHBarMap
open DGSide DGSide.Lift
open scoped TensorProduct
universe u
variable {k I J R S Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [Ring Q] [Algebra k Q] {N : Model k I R} {D : Model k J S}
  {X Y Z : AlgebraDG k}


variable {A₀ : Words k I →ₗ[k] X.T} {V : Words k J →ₗ[k] X.T}
  (m : N.d₁ = 0) (ta : Taylor N X.W X.d A₀) (model : Presentation X D V)
  (a : Trial X N D)


namespace Trial

variable (b : Trial X N D)

theorem pull_sub (V : Words k J →ₗ[k] X.T) {n : ℕ}
    (eq : ∀ v : List I, v.length < n → b.f v = a.f v) :
    Fil n (V.comp (expand b.f) - V.comp (expand a.f)) := by
  intro v hv
  rw [← LinearMap.comp_sub,LinearMap.comp_apply,expand_short _ _ n eq v hv,map_zero]

include m ta model in
theorem gap_change
    (w : List I) (ne : w ≠ [])
    (eq : ∀ v : List I, v.length < w.length → b.f v = a.f v)
    (eh : Fil w.length (b.H - a.H)) :
    b.gap A₀ V (word w) = a.gap A₀ V (word w) +
      V (letter (b.f w - a.f w)) - X.d (b.H (word w) - a.H (word w)) := by
  have bl := pull_sub a b V eq
  have za := (unital_pull a.u (unital_of_taylor model.t)).nil
  have left := conv_congr bl eh za b.zh
  have right := conv_top_left (fil_parity N.g eh) ta.empty
  have zr : (b.H - a.H) (N.b (word w)) = 0 := eh.kill (b_smaller N m w)
  rw [LinearMap.sub_apply,sub_eq_zero] at zr
  have top : (V.comp (expand b.f)) (word w) = (V.comp (expand a.f)) (word w) +
      V (letter (b.f w - a.f w)) := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← expand_change _ _ _ ne eq,map_sub]
    abel
  have rc : conv (LinearMap.mul k (X.T)) (b.H.comp (parity N.g)) A₀ (word w) =
      conv (LinearMap.mul k (X.T)) (a.H.comp (parity N.g)) A₀ (word w) := by
    apply sub_eq_zero.mp
    rw [← LinearMap.sub_apply,← conv_sub₁,← LinearMap.sub_comp]
    exact right
  simp only [gap,residual,LinearMap.sub_apply,LinearMap.add_apply,left,rc,top]
  simp only [LinearMap.comp_apply,zr,map_sub]
  abel

end Trial
#print axioms Trial.gap_change
end HigherReconstruction.HHPrimitive.COS.Back

