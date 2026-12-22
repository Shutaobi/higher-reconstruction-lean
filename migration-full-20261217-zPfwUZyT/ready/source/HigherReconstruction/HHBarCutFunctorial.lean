import HigherReconstruction.HHBarCutTaylor
import HigherReconstruction.HHBarCutTower

/-!
# §4: compatible Taylor comparison throughout the good tower

On the Q side the kernel of a single step need not be concentrated
in the new bottom degree: the next degree contains boundaries as well.
This is different from the corresponding minimal-model projection.
The comparison is compatible with both towers on the nose.
-/

namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable {B : Type u} {E : Model k B R}

variable (P) (c : ℤ)

open HigherReconstruction.BarStageRestriction

variable (t : Transition E M)


theorem bottom_square (neg : c < 0) {x y : P.Trunc c}
    (hx : x ∈ P.truncW c c) (hy : y ∈ P.truncW c c) : x*y = 0 :=
  P.trunc_mul_below c hx hy (by omega)

theorem bottom_actions {i : ℤ} (neg : i < 0) {x y : P.Trunc c}
    (hx : x ∈ P.truncW c c) (hy : y ∈ P.truncW c i) : x*y = 0 ∧ y*x = 0 :=
  ⟨P.trunc_mul_below c hx hy (by omega),P.trunc_mul_below c hy hx (by omega)⟩

variable {c} {b : ℤ}

theorem cutMap_below (h : c ≤ b) {i : ℤ} {x : P.Trunc c}
    (hx : x ∈ P.truncW c i) (hi : i < b) : P.cutMap h x = 0 := by
  have e := P.cutMap_weight h hx
  rwa [P.trunc_below b hi,Submodule.mem_bot] at e

theorem cutMap_above (h : c ≤ b) {i : ℤ} {x : P.Trunc c}
    (hx : x ∈ P.truncW c i) (hi : b < i) : P.cutMap h x = 0 ↔ x = 0 := by
  obtain ⟨v,hv,rfl⟩ := P.trunc_repr c hx
  rw [cutMap_mk,P.projCut_above b hi hv,P.projCut_above c (h.trans_lt hi) hv]

theorem cutMap_at (h : c < b) {x : P.Trunc c} (hx : x ∈ P.truncW c b) :
    P.cutMap h.le x = 0 ↔ ∃ y ∈ P.truncW c (b-1), P.truncD c y = x := by
  obtain ⟨v,hv,rfl⟩ := P.trunc_repr c hx
  rw [cutMap_mk,P.projCut_at b hv]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨P.projCut c y,P.trunc_mem c hy,P.truncD_mk c y⟩
  · rintro ⟨y,hy,e⟩
    obtain ⟨u,hu,rfl⟩ := P.trunc_repr c hy
    have w := P.dQ_grade hu
    rw [Int.sub_add_cancel] at w
    refine ⟨u,hu,sub_eq_zero.mp ((P.projCut_above c h (Submodule.sub_mem _ w hv)).mp ?_)⟩
    rw [map_sub,← P.truncD_mk,e,sub_self]

theorem cutTaylor_natural (h : c ≤ b) (x : Words k B) :
    P.cutMap h (P.cutTaylor c t x) = P.cutTaylor b t x := by
  rw [cutTaylor_apply,cutMap_mk,cutTaylor_apply]

theorem inducedTaylor_natural (h : c ≤ b) (x : StageImage k E.g (c-1)) :
    P.cutMap h (P.inducedTaylor c t x) =
      P.inducedTaylor b t (stageBetween E.g (c-1) (b-1) x) := by
  change P.cutMap h (P.cutTaylor c t x.val) =
    (P.cutTaylor b t).comp (stage E.g (b-1)) x.val
  rw [P.cutTaylor_factors,P.cutTaylor_natural t h]

theorem unaryCut_natural (h : c ≤ b) (x : retained E c) :
    P.cutMap h (P.unaryCut c t x) = P.unaryCut b t (letterStage E b x.val) := by
  rw [unaryCut_apply,cutMap_mk,unaryCut_stage]

theorem inducedTaylor_unital (hc : c ≤ 0) :
    ∃ e : retained E c, e.val = Finsupp.single E.u 1 ∧
      P.inducedTaylor c t ((stage E.g (c-1)).rangeRestrict (letter e.val)) = 1 := by
  have he : Finsupp.single E.u 1 ∈ retained E c := by
    apply (mem_retained E c _).mpr
    intro a ha
    have ea := ((Finsupp.mem_support_single a E.u (1:k)).mp ha).1
    rw [ea,E.unitGrade]
    omega
  refine ⟨⟨_,he⟩,rfl,?_⟩
  rw [inducedTaylor_unary,unaryCut_apply,unaryQ,LinearMap.comp_apply,
    LinearEquiv.coe_coe,t.iUnit,P.one,map_one]

#print axioms bottom_actions
#print axioms cutMap_at
#print axioms inducedTaylor_natural
#print axioms inducedTaylor_unital
end HigherReconstruction.HHBarMap.DGSide

