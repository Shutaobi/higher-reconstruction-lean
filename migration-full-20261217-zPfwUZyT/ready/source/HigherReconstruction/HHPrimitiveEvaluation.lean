import HigherReconstruction.HHPrimitiveUnary

/-!
# §4: unary evaluation of a normalized cocycle is a bimodule map

The two end actions are recovered from the literal Hochschild
differential at arity two. The signed right endpoint has the same
suspension sign as the binary product, so it cancels.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
open scoped TensorProduct

universe u
variable {k R A X : Type u} [Field k] [Ring R] [Algebra k R]
  {q : ℤ} {M : Model k A R} [AddCommGroup X] [Module k X]

private theorem support_eq (L H : Letters k A →ₗ[k] X) (x : Letters k A)
    (basis : ∀ a ∈ x.support, L (Finsupp.single a 1) = H (Finsupp.single a 1)) :
    L x = H x := by
  calc
    L x = x.sum (fun a r => L (Finsupp.single a r)) := by
      rw [← map_finsuppSum,Finsupp.sum_single]
    _ = x.sum (fun a r => H (Finsupp.single a r)) := by
      apply Finsupp.sum_congr
      intro a ha
      have e : Finsupp.single a (x a) = x a • Finsupp.single a (1:k) := by
        rw [Finsupp.smul_single',mul_one]
      rw [e,map_smul,map_smul,basis a ha]
    _ = H x := by rw [← map_finsuppSum,Finsupp.sum_single]

variable [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  (a₁ : SourceActions M q) (minimal : ∀ a, M.m [a] = 0) (deep : q ≤ -2)
  {D : Actions k R X}
  (z : cochains k X M.g M.u (-q)) (hz : d M D (-q) z = 0)

omit [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)] in
include minimal hz in
theorem cocycle_pair (a b : A) :
    koszulSign k (M.g a) • z.val (letter
      (targetPair M.g M.m (Finsupp.single a 1) (Finsupp.single b 1))) +
      D.left (M.proj (Finsupp.single a 1)) (z.val (word [b])) -
      koszulSign k (M.g a) • D.right (M.proj (Finsupp.single b 1)) (z.val (word [a])) = 0 := by
  have eq : delta M D z.val (word [a,b]) = 0 :=
    LinearMap.congr_fun (congrArg Subtype.val hz) (word [a,b])
  have hr := right_term M D z.val [a] b
  simp only [List.cons_append,List.nil_append,degree,List.map_singleton,List.sum_singleton] at hr
  have pair : M.m [a,b] = koszulSign k (M.g a) •
      targetPair M.g M.m (Finsupp.single a 1) (Finsupp.single b 1) := by
    have hh := pair_sign (h := M.g) (corestrict.comp (insertionBar M.g M.m)) a b
    have hread : (corestrict.comp (insertionBar M.g M.m)) (word [a,b]) = M.m [a,b] := by
      rw [corestrict_insertion,taylor_word]
    rwa [hread] at hh
  rwa [delta_eq,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    Model.b,insertion_pair _ minimal,conv_τ_left,hr,pair,map_smul,map_smul] at eq

include a₁ minimal deep hz in
theorem cocycle_left (r : R) (x : Top k M.g q) :
    evOne z ((actions k R (Top k M.g q)).left r x) = D.left r (evOne z x) := by
  have eq := proj_ext a₁.onto
    ((evOne z).comp ((actions k R (Top k M.g q)).left.flip x))
    (D.left.flip (evOne z x)) (fun a ha => by
      change z.val (letter (out k M.g q ((actions k R (Top k M.g q)).left
        (M.proj (Finsupp.single a 1)) x))) = _
      rw [← a₁.left a ha]
      let E := z.val.comp letter
      exact support_eq (E.comp (targetPair M.g M.m (Finsupp.single a 1)))
        ((D.left (M.proj (Finsupp.single a 1))).comp E) (out k M.g q x) (fun b hb => by
          have wt := out_weight x hb
          have h := cocycle_pair minimal z hz a b
          rw [ha,sign_neg_one,neg_one_smul,M.projGrade b (by omega),
            map_zero,LinearMap.zero_apply,smul_zero,sub_zero,neg_add_eq_zero] at h
          simp only [E,LinearMap.comp_apply,letter_single,one_smul]
          exact h))
  exact LinearMap.congr_fun eq r

include a₁ minimal deep hz in
theorem cocycle_right (r : R) (x : Top k M.g q) :
    evOne z ((actions k R (Top k M.g q)).right r x) = D.right r (evOne z x) := by
  have eq := proj_ext a₁.onto
    ((evOne z).comp ((actions k R (Top k M.g q)).right.flip x))
    (D.right.flip (evOne z x)) (fun b hb => by
      change z.val (letter (out k M.g q ((actions k R (Top k M.g q)).right
        (M.proj (Finsupp.single b 1)) x))) = _
      rw [← a₁.right b hb]
      let E := z.val.comp letter
      exact support_eq (E.comp ((targetPair M.g M.m).flip (Finsupp.single b 1)))
        ((D.right (M.proj (Finsupp.single b 1))).comp E) (out k M.g q x) (fun a ha => by
          have wt := out_weight x ha
          have h := cocycle_pair minimal z hz a b
          rw [M.projGrade a (by omega),map_zero,LinearMap.zero_apply,
            add_zero,sub_eq_zero] at h
          have h' := congrArg (fun y : X => koszulSign k (M.g a) • y) h
          simp only [E,LinearMap.comp_apply,LinearMap.flip_apply,letter_single,one_smul]
          simpa only [sign_smul_involutive] using h'))
  exact LinearMap.congr_fun eq r

variable [Module (Env k R) X] [IsScalarTower k (Env k R) X]

/-- Actual unary evaluation on the vector space of cycles. -/
def evalCycles :
    LinearMap.ker (d M (actions k R X) (-q)) →ₗ[k] (Top k M.g q →ₗ[Env k R] X) where
  toFun x := envLift (evOne x.val) (cocycle_left a₁ minimal deep x.val (LinearMap.mem_ker.mp x.property))
    (cocycle_right a₁ minimal deep x.val (LinearMap.mem_ker.mp x.property))
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

#print axioms cocycle_pair
#print axioms cocycle_left
#print axioms cocycle_right
#print axioms evalCycles
end HigherReconstruction.HHPrimitive

