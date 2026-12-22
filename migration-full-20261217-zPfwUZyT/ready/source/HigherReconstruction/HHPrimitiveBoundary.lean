import HigherReconstruction.HHPrimitiveEta

/-!
# §4 critical quotient: cycles in the first nonzero degree

The differential of any degree −q cochain lands in the lower complex
exactly when its restriction to the top is a bimodule map. In the only
possible dropped singleton the differential vanishes by minimality.
The two possible dropped pairs are checked with their actual signs.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}


theorem d_single (minimal : ∀ a, M.m [a] = 0) (deep : q ≤ -2)
    (z : cochains k X M.g M.u (-q)) (a : A) :
    (d M D (-q) z).val (word [a]) = 0 := by
  have hr := right_term M D z.val [] a
  rw [List.nil_append] at hr
  have emp : z.val (word []) = 0 :=
    mem_cochains.mp z.property [] (.inr (by simp [degree]; omega))
  have h := insertion_letter M.g minimal (Finsupp.single a 1)
  rw [letter_single,one_smul] at h
  rw [d_apply,delta_eq,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    Model.b,h,conv_τ_left,hr,emp,map_zero,map_zero,map_zero,smul_zero,add_zero,sub_zero]

variable [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) X] [IsScalarTower k (Env k R) X]
  (a₁ : SourceActions M q) (minimal : ∀ a, M.m [a] = 0) (deep : q ≤ -2)

include a₁ minimal deep in
theorem below_d_of_bimodule (z : cochains k X M.g M.u (-q)) (y : Top k M.g q →ₗ[Env k R] X)
    (hy : y.restrictScalars k = evOne z) :
    Below M q (d M (actions k R X) (-q) z) := by
  apply (below_iff _).mpr
  intro w hw
  by_cases good : degree M.g w = -(-q+1)
  · obtain ⟨a,ha,wt⟩ := dropped hw
    have bound := degree_mem_bound M.g M.nonpos ha
    have pos := List.length_pos_of_mem ha
    have len : w.length ≤ 2 := by omega
    match w with
    | [] => exact False.elim (List.not_mem_nil ha)
    | [b] => exact d_single minimal deep z b
    | [b,c] =>
      have h₁ := M.nonpos b
      have h₂ := M.nonpos c
      simp [degree] at good
      simp at ha
      have pair : (M.g b = -1 ∧ M.g c = q) ∨ (M.g b = q ∧ M.g c = -1) := by
        rcases ha with rfl | rfl <;> omega
      rcases pair with ⟨hb,hc⟩ | ⟨hb,hc⟩
      · rw [d_left a₁ minimal deep _ z b c hb hc, ← hy]
        simp only [LinearMap.restrictScalars_apply,map_left,neg_add_cancel]
      · rw [d_right a₁ minimal deep _ z b c hb hc, ← hy]
        simp only [LinearMap.restrictScalars_apply,map_right,sub_self,smul_zero]
    | _ :: _ :: _ :: _ => simp at len
  · exact mem_cochains.mp (d M (actions k R X) (-q) z).property w (.inr good)

variable (z : cochains k X M.g M.u (-q)) (hz : Below M q (d M (actions k R X) (-q) z))

include a₁ minimal deep hz in
theorem below_left (r : R) (x : Top k M.g q) :
    evOne z ((actions k R (Top k M.g q)).left r x) = (actions k R X).left r (evOne z x) := by
  have eq := proj_ext a₁.onto
    ((evOne z).comp ((actions k R (Top k M.g q)).left.flip x))
    ((actions k R X).left.flip (evOne z x)) (fun a ha => by
      let t := M.proj (Finsupp.single a 1)
      have h := top_ext ((evOne z).comp ((actions k R (Top k M.g q)).left t))
        (((actions k R X).left t).comp (evOne z)) fun b hb => by
          have e := (below_iff _).mp hz [a,b] (fun keep => by
            have := keep b (by simp)
            omega)
          rw [d_left a₁ minimal deep _ z a b ha hb,neg_add_eq_zero] at e
          exact e
      exact LinearMap.congr_fun h x)
  exact LinearMap.congr_fun eq r

include a₁ minimal deep hz in
theorem below_right (r : R) (x : Top k M.g q) :
    evOne z ((actions k R (Top k M.g q)).right r x) = (actions k R X).right r (evOne z x) := by
  have eq := proj_ext a₁.onto
    ((evOne z).comp ((actions k R (Top k M.g q)).right.flip x))
    ((actions k R X).right.flip (evOne z x)) (fun b hb => by
      let t := M.proj (Finsupp.single b 1)
      have h := top_ext ((evOne z).comp ((actions k R (Top k M.g q)).right t))
        (((actions k R X).right t).comp (evOne z)) fun a ha => by
          have e := (below_iff _).mp hz [a,b] (fun keep => by
            have := keep a (by simp)
            omega)
          rw [d_right a₁ minimal deep _ z a b ha hb] at e
          have e' := congrArg (fun t : X => koszulSign k q • t) e
          simp only [sign_smul_involutive,smul_zero,sub_eq_zero] at e'
          exact e'
      exact LinearMap.congr_fun h x)
  exact LinearMap.congr_fun eq r

def asLayer : Top k M.g q →ₗ[Env k R] X :=
  envLift (evOne z) (below_left a₁ minimal deep z hz) (below_right a₁ minimal deep z hz)

include a₁ minimal deep in
theorem below_d_iff :
    Below M q (d M (actions k R X) (-q) z) ↔
    ∃ y : Top k M.g q →ₗ[Env k R] X, y.restrictScalars k = evOne z :=
  ⟨fun hz => ⟨asLayer a₁ minimal deep z hz,rfl⟩,fun ⟨y,hy⟩ =>
    below_d_of_bimodule a₁ minimal deep z y hy⟩

#print axioms d_single
#print axioms below_d_of_bimodule
#print axioms asLayer
#print axioms below_d_iff
end HigherReconstruction.HHPrimitive

