import HigherReconstruction.HHCellLayer

/-!
# The binary defect is a dg boundary with a specified primitive

This is the degree-two component of the full Taylor equation. The
primitive has the Koszul sign of the *suspended* first input, with a
minus sign from b₁ = −s d. No multiplicativity of g₁ at chain level
and no minimality of the dg target are assumed.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Layer
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone

universe u
variable {k R Q A B : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  {M : Model k A R} {N : Model k B R} (P : DGSide N Q) (t : Transition M N)
  (hm : M.d₁ = 0) (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (q : ℤ)


theorem taylor_letter (x : Letters k A) : P.taylorQ t (letter x) = P.unaryQ t x := by
  have h : (P.taylorQ t).comp letter = P.unaryQ t := by
    apply ext_letter
    intro a
    rw [LinearMap.comp_apply,letter_single,one_smul,P.taylorQ_word t [a] (by simp),
        DGSide.unaryQ,LinearMap.comp_apply,LinearEquiv.coe_coe,unary_single]
  exact LinearMap.congr_fun h x

theorem quadratic_two (a b : A) :
    DGSide.quadratic M.g (P.taylorQ t) (word [a,b]) =
      koszulSign k (M.g a) • (P.unsuspend (t.f [a]) * P.unsuspend (t.f [b])) := by
  have z : P.taylorQ t (word []) = 0 := by
    rw [P.taylorQ_eq,LinearMap.comp_apply,taylor_word]
    exact map_zero _
  rw [DGSide.quadratic_word]
  have e : splits [a,b] = [([],[a,b]),([a],[b]),([a,b],[])] := rfl
  simp only [e,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z,zero_mul,mul_zero,
    smul_zero,zero_add,add_zero,P.taylorQ_word t [a] (by simp),P.taylorQ_word t [b] (by simp),
    degree]

def correction (a b : A) : Q := -koszulSign k (M.g a) • P.unsuspend (t.f [a,b])

theorem correction_grade (a b : A) :
    correction P t a b ∈ P.weight (M.g a + M.g b + 1) := by
  apply Submodule.smul_mem
  apply P.weight_vec
  intro c hc
  have h := t.grade [a,b] (by simp) c hc
  simp only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
  omega

include hm in
theorem binary (a b : A) :
    P.dQ (correction P t a b) =
      P.unaryQ t (targetPair M.g M.m (Finsupp.single a 1) (Finsupp.single b 1)) -
        P.unsuspend (t.f [a]) * P.unsuspend (t.f [b]) := by
  have min (x : A) : M.m [x] = 0 := by
    have h := LinearMap.congr_fun hm (Finsupp.single x 1)
    rwa [Model.d₁,unary_single,LinearMap.zero_apply] at h
  have pair : M.m [a,b] = koszulSign k (M.g a) •
      targetPair M.g M.m (Finsupp.single a 1) (Finsupp.single b 1) := by
    have hh := pair_sign (h:=M.g) (corestrict.comp (insertionBar M.g M.m)) a b
    have hread : (corestrict.comp (insertionBar M.g M.m)) (word [a,b]) = M.m [a,b] := by
      rw [corestrict_insertion,taylor_word]
    rwa [hread] at hh
  have h := LinearMap.congr_fun (P.taylorQ_equation t) (word [a,b])
  rw [LinearMap.comp_apply,Model.b,insertion_pair _ min,taylor_letter,pair,map_smul,
      LinearMap.add_apply,LinearMap.neg_apply,LinearMap.comp_apply,P.taylorQ_word t _ (by simp),
      quadratic_two] at h
  have e := congrArg (fun z : Q => koszulSign k (M.g a) • z) h
  dsimp only at e
  rw [smul_add,smul_neg,sign_smul_involutive,sign_smul_involutive] at e
  rw [e,add_sub_cancel_right,correction,map_smul,neg_smul]

end HigherReconstruction.HHPrimitive.Layer
