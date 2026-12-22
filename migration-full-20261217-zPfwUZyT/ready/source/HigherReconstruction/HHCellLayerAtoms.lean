import HigherReconstruction.HHCellLayerModule

/-!
# The transported representation has exactly the two binary actions

This computation is two-sided: a scalar on the right generally has a
different Koszul sign in the suspended formula.  Each sign is accounted
for by the primitive associated to the *ordered* pair of letters.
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


variable (hP : HHSemi.Presents P)

def prodAtom (M : Model k A R) (q : ℤ) (a b : A)
    (h : M.g a + M.g b + 1 = q) : Top k M.g q :=
  ⟨targetPair M.g M.m (Finsupp.single a 1) (Finsupp.single b 1), by
    have pair : M.m [a,b] = koszulSign k (M.g a) •
        targetPair M.g M.m (Finsupp.single a 1) (Finsupp.single b 1) := by
      have hh := pair_sign (h:=M.g) (corestrict.comp (insertionBar M.g M.m)) a b
      have hread : (corestrict.comp (insertionBar M.g M.m)) (word [a,b]) = M.m [a,b] := by
        rw [corestrict_insertion,taylor_word]
      rwa [hread] at hh
    have u : targetPair M.g M.m (Finsupp.single a 1) (Finsupp.single b 1) =
        koszulSign k (M.g a) • M.m [a,b] := by rw [pair, sign_smul_involutive]
    rw [u]
    apply Submodule.smul_mem
    apply (Finsupp.mem_supported k _).mpr
    intro c hc
    have hg := M.grade [a,b] (by simp) c hc
    simp only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hg
    exact hg.trans h⟩

theorem prod_left (a : A) (ha : M.g a = -1) (b : A) (hb : M.g b = q) :
    letI := envModule P t hm q hP qi
    prodAtom M q a b (by omega) =
      leftIncl k R (M.proj (Finsupp.single a 1)) • basisQ k M.g q b hb := by
  letI := envModule P t hm q hP qi
  apply onH_injective P t hm qi q
  rw [action_eval P t hm qi q hP,← scalarLift_apply P t a ha,onH_apply,onH_apply,
    hP.env_left_class,← sub_eq_zero,← map_sub,HHSemi.cls_zero]
  refine ⟨correction P t a b,?_,?_⟩
  · rw [show q+1-1 = M.g a+M.g b+1 by omega]
    exact correction_grade P t a b
  · change _ = (lift P t hm q _).val - P.unsuspend (t.f [a]) *
        (lift P t hm q (basisQ k M.g q b hb)).val
    rw [lift_atom]
    exact binary P t hm a b

theorem prod_right (a : A) (ha : M.g a = -1) (b : A) (hb : M.g b = q) :
    letI := envModule P t hm q hP qi
    prodAtom M q b a (by omega) =
      rightIncl k R (MulOpposite.op (M.proj (Finsupp.single a 1))) • basisQ k M.g q b hb := by
  letI := envModule P t hm q hP qi
  apply onH_injective P t hm qi q
  rw [action_eval P t hm qi q hP,← scalarLift_apply P t a ha,onH_apply,onH_apply,
    hP.env_right_class,← sub_eq_zero,← map_sub,HHSemi.cls_zero]
  refine ⟨correction P t b a,?_,?_⟩
  · rw [show q+1-1 = M.g b+M.g a+1 by omega]
    exact correction_grade P t b a
  · change _ = (lift P t hm q _).val -
        (lift P t hm q (basisQ k M.g q b hb)).val * P.unsuspend (t.f [a])
    rw [lift_atom]
    exact binary P t hm b a

end HigherReconstruction.HHPrimitive.Layer
