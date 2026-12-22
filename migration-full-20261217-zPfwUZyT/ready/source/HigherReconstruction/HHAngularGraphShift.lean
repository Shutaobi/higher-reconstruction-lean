import HigherReconstruction.HHAngularGraphGroundRows
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic

/-! Retain all integral powers on the purely cubic branch. The same
geometry and ordered lists fix the answer simultaneously; replacing
u on one vertex by u^r translates the true output by r−1. There is no
θ coefficient or η slot here, hence no usable internal arrow. -/
namespace CubicSector

variable (G : Geometry K k) (P : Palette k I)
def neutral (j : Weight.Key I) : Weight.Key I := {j with r := 1}
def extra (js : List (Weight.Key I)) := (js.map (fun j => j.r - 1)).sum

def shifted (js : List (Weight.Key I)) : Arrays P :=
  fun w => Unfold.shift (extra js) (G.pureRow P (js.map neutral) w)

theorem true_operator (js : List (Weight.Key I)) (w : List (E P)) :
    P.basic.repr.symm (shifted G P js w) =
      period k (extra js) • P.basic.repr.symm (G.pureRow P (js.map neutral) w) := by
  rw [shifted]
  apply P.basic.repr.injective
  rw [LinearEquiv.apply_symm_apply,← P.shift_basic,LinearEquiv.apply_symm_apply]

theorem neutral_degree (js : List (Weight.Key I)) :
    ((js.map neutral).map Geometry.order).sum = (js.map Geometry.order).sum ∧
    ((js.map neutral).map intChange).sum + 2*extra js = (js.map intChange).sum ∧
    ((js.map neutral).map extChange).sum = (js.map extChange).sum := by
  induction js with
  | nil => simp [extra]
  | cons j js ih =>
    have a : Geometry.order (neutral j) = Geometry.order j := rfl
    have b : intChange (neutral j) + 2*(j.r-1) = intChange j := by
      rw [intChange,intChange,a,Weight.deg,Weight.deg]
      dsimp only [neutral];omega
    have c : extChange (neutral j) = extChange j := rfl
    simp only [extra,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem neutral_row (js : List (Weight.Key I)) (h : ∀ j ∈ js,j.r = 1) :
    shifted G P js = G.pureRow P js := by
  have q : js.map neutral = js := by
    refine (List.map_congr_left (g:=id) (fun j hj => ?_)).trans (List.map_id _)
    have v := h j hj
    simp only [neutral,← v,id]
  have e : extra js = 0 := by
    induction js with
    | nil => rfl
    | cons a js ih =>
      have n := h a List.mem_cons_self
      have r := ih (fun j hj => h j (List.mem_cons_of_mem a hj)) (List.cons.inj q).2
      rw [extra,List.map_cons,List.sum_cons,n,sub_self,zero_add]
      exact r
  funext w
  rw [shifted,q,e,shift_zero]

theorem unit (js : List (Weight.Key I)) : Taylor.norm (P.u,0) (shifted G P js) := by
  intro w hw
  have h := ((tail_iff P).mp (G.pure_tail (P:=P) 0 (js.map neutral))).1.1
  rw [shifted,h w hw,map_zero]

theorem support (js : List (Weight.Key I)) (w : List (E P)) (z : E P)
    (hz : z ∈ (shifted G P js w).support) :
    (js.map Geometry.order).sum = (w.length:ℤ)+2*(js.length:ℤ)-2 ∧
    Taylor.changeInt P false w z = (js.map intChange).sum ∧
    Taylor.changeExt P w z = (js.map extChange).sum := by
  rw [shifted,Unfold.shift,Finsupp.lmapDomain_apply] at hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
  obtain ⟨a,b,c⟩ := G.pure_support (P:=P) hy
  obtain ⟨p,r,t⟩ := neutral_degree js
  rw [List.length_map,p] at a
  rw [← r,← t,← b,← c]
  refine ⟨a,?_,rfl⟩
  simp only [Taylor.changeInt,Taylor.internal,Unfold.wt,step]
  omega

theorem guarded (js : List (Weight.Key I)) (W : ℕ) :
    shifted G P js ∈ tail P .even (W:ℤ) (depth W js) (index js) :=
  tail_by_change W js _ (unit G P js) (support G P js)

#print axioms true_operator
#print axioms neutral_row
#print axioms support
#print axioms guarded
end CubicSector
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
