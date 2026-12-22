import HigherReconstruction.HHBarLiftCycle

/-!
# §4: affine variation at one arity

The change of a candidate starts in arity n. The gauge defect there
changes by precisely the target unary map on the changed Taylor vector
minus the dg differential of the changed homotopy vector. This is an
equality of actual elements of the good quotient, not just classes.
-/
noncomputable section
namespace HigherReconstruction.HHBarMap.DGSide.Lift
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
  HigherReconstruction.BarBianchi HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.HHPrimitive
open scoped TensorProduct
universe u
variable {k I J R R' A S Q : Type u} [Field k]
  [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q]
  {M : Model k A S} {P : DGSide M Q} {c : ℤ}
  {N : Model k I R} {N' : Model k J R'}


variable {D : Model k J S} {h : c ≤ 0}
  {A₀ : Words k I →ₗ[k] P.Trunc c} {V : Words k J →ₗ[k] P.Trunc c}
  {U : Letters k J →ₗ[k] P.Trunc c}
  (m : N.d₁ = 0) (ta : Twisting P c N A₀) (model : P.IsTruncationModel h D V U)
  (a : Candidate P c N D)


theorem conv_congr {w : List I} {L L' K K' : Words k I →ₗ[k] Q}
    (dl : Fil w.length (L' - L)) (dk : Fil w.length (K' - K))
    (z : L (word []) = 0) (z' : K' (word []) = 0) :
    conv (LinearMap.mul k Q) L' K' (word w) = conv (LinearMap.mul k Q) L K (word w) := by
  have e := conv_top_left dl z'
  have r := conv_top_right z dk
  rw [conv_sub₁,LinearMap.sub_apply,sub_eq_zero] at e
  rw [conv_sub₂,LinearMap.sub_apply,sub_eq_zero] at r
  exact e.trans r

namespace Candidate

variable (b : Candidate P c N D)

theorem pull_sub (V : Words k J →ₗ[k] P.Trunc c) {n : ℕ}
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
      U (b.f w - a.f w) - P.truncD c (b.H (word w) - a.H (word w)) := by
  have bl := pull_sub a b V eq
  have za := (unital_pull a.u (target_twist model).un).nil
  have left := conv_congr bl eh za b.zh
  have right := conv_top_left (fil_parity N.g eh) ta.un.nil
  have zr : (b.H - a.H) (N.b (word w)) = 0 := eh.kill (b_smaller N m w)
  rw [LinearMap.sub_apply,sub_eq_zero] at zr
  have au : V (letter (b.f w - a.f w)) = U (b.f w - a.f w) := model.2.2.2.2.2.2.2.2.1 _
  have top : (V.comp (expand b.f)) (word w) = (V.comp (expand a.f)) (word w) +
      U (b.f w - a.f w) := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← au,← expand_change _ _ _ ne eq,map_sub]
    abel
  have rc : conv (LinearMap.mul k (P.Trunc c)) (b.H.comp (parity N.g)) A₀ (word w) =
      conv (LinearMap.mul k (P.Trunc c)) (a.H.comp (parity N.g)) A₀ (word w) := by
    apply sub_eq_zero.mp
    rw [← LinearMap.sub_apply,← conv_sub₁,← LinearMap.sub_comp]
    exact right
  simp only [gap,residual,LinearMap.sub_apply,LinearMap.add_apply,left,rc,top]
  simp only [LinearMap.comp_apply,zr,map_sub]
  abel

end Candidate
#print axioms Candidate.gap_change
end HigherReconstruction.HHBarMap.DGSide.Lift

