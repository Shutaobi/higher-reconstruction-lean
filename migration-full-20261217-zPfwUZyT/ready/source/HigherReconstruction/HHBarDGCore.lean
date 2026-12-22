import HigherReconstruction.HHBarCutUnary

/-!
# §4: the dg target's Taylor equation in unsuspended coordinates

We work with the actual noncommutative multiplication on Q. The sign
on the first tensor factor uses the full suspended degree of the left
word. The twisting equation below is computed from the given A∞-map
identity, not an additional hypothesis on the Taylor coefficients.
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

open HigherReconstruction.BarNormalizedDefect

noncomputable def coreQ : Words k A →ₗ[k] Q := P.unsuspend.toLinearMap.comp corestrict

theorem coreQ_word (w : List A) :
    P.coreQ (word w) = match w with
    | [a] => P.unsuspend (Finsupp.single a 1)
    | _ => 0 := by
  rw [coreQ,LinearMap.comp_apply,LinearEquiv.coe_coe,corestrict_word]
  match w with
  | [] => exact map_zero _
  | [_] => rfl
  | _::_::_ => exact map_zero _

noncomputable def quadratic {Z : Type u} [Ring Z] [Algebra k Z] (g : B → ℤ)
    (F : Words k B →ₗ[k] Z) : Words k B →ₗ[k] Z :=
  conv (LinearMap.mul k Z) (F.comp (parity g)) F

theorem quadratic_word {Z : Type u} [Ring Z] [Algebra k Z] (g : B → ℤ)
    (F : Words k B →ₗ[k] Z) (w : List B) :
    quadratic g F (word w) =
      ((splits w).map fun x => koszulSign k (degree g x.1) •
        (F (word x.1) * F (word x.2))).sum := by
  simp only [quadratic,conv_word,LinearMap.comp_apply,parity_word,map_smul,
    LinearMap.smul_apply,LinearMap.mul_apply']

theorem coreQ_quadratic (a : A) (w : List A) :
    quadratic M.g P.coreQ (word (a::w)) =
      koszulSign k (M.g a) • (P.unsuspend (Finsupp.single a 1) * P.coreQ (word w)) := by
  rw [quadratic_word,splits,List.map_cons,List.sum_cons,List.map_map]
  rw [coreQ_word P [],zero_mul,smul_zero,zero_add]
  cases w with
  | nil => simp [splits,coreQ_word]
  | cons b w =>
    rw [splits,List.map_cons,List.sum_cons,List.map_map]
    have e : ((splits w).map (fun x => koszulSign k (degree M.g (a::b::x.1)) •
        (P.coreQ (word (a::b::x.1)) * P.coreQ (word x.2)))).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨⟨l,r⟩,_,rfl⟩ := List.mem_map.mp hz
      simp [coreQ_word]
    simp only [Function.comp_def]
    rw [e,add_zero,coreQ_word P [a]]
    simp [degree]

theorem coreQ_equation :
    P.coreQ.comp M.b = -(P.dQ.comp P.coreQ) + quadratic M.g P.coreQ := by
  have e : P.coreQ.comp M.b = P.unsuspend.toLinearMap.comp (taylor M.m) := by
    rw [coreQ,Model.b,LinearMap.comp_assoc,corestrict_insertion]
  rw [e]
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,taylor_word,
    LinearMap.add_apply,LinearMap.neg_apply,LinearMap.comp_apply]
  match w with
  | [] => simp [quadratic_word,splits,coreQ_word]
  | [a] => simp [coreQ_quadratic,coreQ_word,dQ_apply,Model.d₁]
  | [a,b] => simp [coreQ_quadratic,coreQ_word,P.binary]
  | a :: b :: e :: w =>
    simp [coreQ_quadratic,coreQ_word,P.higher (a::b::e::w) (by simp)]

noncomputable def taylorQ : Words k B →ₗ[k] Q := P.coreQ.comp (expand t.f)

theorem taylorQ_eq : P.taylorQ t = P.unsuspend.toLinearMap.comp (taylor t.f) := by
  rw [taylorQ,coreQ,LinearMap.comp_assoc,corestrict_expand]

theorem taylorQ_word (w : List B) (ne : w ≠ []) :
    P.taylorQ t (word w) = P.unsuspend (t.f w) := by
  rw [taylorQ_eq,LinearMap.comp_apply,LinearEquiv.coe_coe,taylor_word]
  cases w with
  | nil => contradiction
  | cons => rfl

theorem taylorQ_equation :
    (P.taylorQ t).comp E.b = -(P.dQ.comp (P.taylorQ t)) + quadratic E.g (P.taylorQ t) := by
  rw [taylorQ,LinearMap.comp_assoc,← t.amap,← LinearMap.comp_assoc,coreQ_equation,
    LinearMap.add_comp,LinearMap.neg_comp,LinearMap.comp_assoc,quadratic,quadratic,
    conv_pre _ _ _ (expand_is_coalgebra t.f),LinearMap.comp_assoc,parity_expand t.grade,
    LinearMap.comp_assoc]

theorem quadratic_map {Z Z' : Type u} [Ring Z] [Algebra k Z] [Ring Z'] [Algebra k Z']
    (g : B → ℤ) (F : Words k B →ₗ[k] Z) (π : Z →ₐ[k] Z') :
    π.toLinearMap.comp (quadratic g F) = quadratic g (π.toLinearMap.comp F) := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,quadratic_word,quadratic_word,AlgHom.toLinearMap_apply,map_list_sum,
    List.map_map]
  simp only [Function.comp_def,map_smul,map_mul,LinearMap.comp_apply,AlgHom.toLinearMap_apply]

#print axioms coreQ_equation
#print axioms taylorQ_equation
#print axioms quadratic_map
end HigherReconstruction.HHBarMap.DGSide

