import HigherReconstruction.HHPrimitiveLow

/-!
# §4: zero extension η, degree −q, and the critical binary formulas

The layer is the literal degree q summand of the suspension. The unary
extension η has no extra sign: b₂ carries koszulSign of the first
suspended input; hence δη on (a,x) is −η(ax)+aη(x), and on (x,a)
is (−1)^q [η(xa)−η(x)a]. These formulae hold for any degree −q cochain.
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


def basisQ (k : Type u) [Field k] (g : A → ℤ) (q : ℤ) (a : A) (ha : g a = q) :
    Top k g q :=
  ⟨Finsupp.single a 1,(Finsupp.mem_supported k _).mpr fun b hb =>
    (congrArg g ((Finsupp.mem_support_single b a (1:k)).mp hb).1).trans ha⟩

def projectQ (k : Type u) [Field k] (g : A → ℤ) (q : ℤ) : Letters k A →ₗ[k] Top k g q :=
  Finsupp.linearCombination k (fun a => if h : g a = q then basisQ k g q a h else 0)

theorem projectQ_single (g : A → ℤ) (q : ℤ) (a : A) :
    projectQ k g q (Finsupp.single a 1) =
      if h : g a = q then basisQ k g q a h else 0 := by
  rw [projectQ,Finsupp.linearCombination_single,one_smul]

theorem projectQ_out (g : A → ℤ) (x : Top k g q) : projectQ k g q (out k g q x) = x := by
  apply Subtype.ext
  change out k g q (projectQ k g q x.val) = x.val
  rw [projectQ,Finsupp.linearCombination_apply,map_finsuppSum]
  conv => rhs; rw [← Finsupp.sum_single x.val]
  apply Finsupp.sum_congr
  intro a ha
  have eq : g a = q := out_weight x ha
  rw [dif_pos eq,map_smul]
  change x.val a • Finsupp.single a (1:k) = Finsupp.single a (x.val a)
  rw [Finsupp.smul_single',mul_one]

theorem top_ext {g : A → ℤ} (L H : Top k g q →ₗ[k] X)
    (test : ∀ a (ha : g a = q), L (basisQ k g q a ha) = H (basisQ k g q a ha)) : L = H := by
  have eq : L.comp (projectQ k g q) = H.comp (projectQ k g q) := by
    apply Finsupp.lhom_ext
    intro a r
    rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by
      rw [Finsupp.smul_single',mul_one],map_smul,map_smul,LinearMap.comp_apply,
       LinearMap.comp_apply,projectQ_single]
    by_cases h : g a = q
    · rw [dif_pos h,test]
    · rw [dif_neg h,map_zero,map_zero]
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun eq (out k g q x)
  rwa [LinearMap.comp_apply,LinearMap.comp_apply,projectQ_out] at h

def eta (M : Model k A R) (deep : q ≤ -2) (y : Top k M.g q →ₗ[k] X) :
    cochains k X M.g M.u (-q) := by
  refine ⟨y.comp ((projectQ k M.g q).comp corestrict),mem_cochains.mpr ?_⟩
  intro w hw
  rw [LinearMap.comp_apply,LinearMap.comp_apply,corestrict_word]
  match w with
  | [] => rw [map_zero,map_zero]
  | [a] =>
    have ha : M.g a ≠ q := by
      rcases hw with hw | hw
      · have e : M.u = a := List.mem_singleton.mp hw
        rw [← e,M.unitGrade]
        omega
      · simpa [degree] using hw
    rw [projectQ_single, dif_neg ha, map_zero]
  | _ :: _ :: _ => rw [map_zero,map_zero]

theorem eta_ev (deep : q ≤ -2) (y : Top k M.g q →ₗ[k] X) :
    evOne (eta M deep y) = y := by
  apply top_ext
  intro a ha
  change y (projectQ k M.g q (corestrict (letter (Finsupp.single a 1)))) = y _
  rw [letter_single,one_smul,corestrict_word,projectQ_single,dif_pos ha]

theorem ev_basis (z : cochains k X M.g M.u (-q)) (a : A) (ha : M.g a = q) :
    evOne z (basisQ k M.g q a ha) = z.val (word [a]) := by
  change z.val (letter (Finsupp.single a 1)) = _
  rw [letter_single,one_smul]

theorem d_pair (minimal : ∀ a, M.m [a] = 0)
    (z : cochains k X M.g M.u (-q)) (a b : A) :
    (d M D (-q) z).val (word [a,b]) =
    koszulSign k (M.g a) • z.val (letter
      (targetPair M.g M.m (Finsupp.single a 1) (Finsupp.single b 1))) +
      D.left (M.proj (Finsupp.single a 1)) (z.val (word [b])) -
      koszulSign k (M.g a) • D.right (M.proj (Finsupp.single b 1)) (z.val (word [a])) := by
  have hr := right_term M D z.val [a] b
  simp only [List.cons_append,List.nil_append,degree,List.map_singleton,List.sum_singleton] at hr
  have pair := pair_sign (h := M.g) (corestrict.comp (insertionBar M.g M.m)) a b
  have hread : (corestrict.comp (insertionBar M.g M.m)) (word [a,b]) = M.m [a,b] := by
    rw [corestrict_insertion,taylor_word]
  rw [hread] at pair
  rw [d_apply,delta_eq,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    Model.b,insertion_pair _ minimal,conv_τ_left,hr,pair,map_smul,map_smul]

variable [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  (a₁ : SourceActions M q) (minimal : ∀ a, M.m [a] = 0) (deep : q ≤ -2)

include a₁ minimal deep in
theorem d_left (D : Actions k R X) (z : cochains k X M.g M.u (-q))
    (a b : A) (ha : M.g a = -1) (hb : M.g b = q) :
    (d M D (-q) z).val (word [a,b]) =
      -(evOne z ((actions k R (Top k M.g q)).left (M.proj (Finsupp.single a 1))
        (basisQ k M.g q b hb))) +
      D.left (M.proj (Finsupp.single a 1)) (evOne z (basisQ k M.g q b hb)) := by
  rw [d_pair minimal,ha,sign_neg_one,neg_one_smul,M.projGrade b (by omega),map_zero,
      LinearMap.zero_apply,smul_zero,sub_zero,ev_basis]
  have h := a₁.left a ha (basisQ k M.g q b hb)
  change targetPair M.g M.m (Finsupp.single a 1) (Finsupp.single b 1) = _ at h
  rw [h]
  rfl

include a₁ minimal deep in
theorem d_right (D : Actions k R X) (z : cochains k X M.g M.u (-q))
    (a b : A) (ha : M.g a = q) (hb : M.g b = -1) :
    (d M D (-q) z).val (word [a,b]) = koszulSign k q •
      (evOne z ((actions k R (Top k M.g q)).right (M.proj (Finsupp.single b 1))
        (basisQ k M.g q a ha)) -
      D.right (M.proj (Finsupp.single b 1)) (evOne z (basisQ k M.g q a ha))) := by
  rw [d_pair minimal,ha,M.projGrade a (by omega),map_zero,LinearMap.zero_apply,add_zero,
      smul_sub,ev_basis]
  have h := a₁.right b hb (basisQ k M.g q a ha)
  change targetPair M.g M.m (Finsupp.single a 1) (Finsupp.single b 1) = _ at h
  rw [h]
  rfl

#print axioms projectQ_out
#print axioms eta_ev
#print axioms d_left
#print axioms d_right
end HigherReconstruction.HHPrimitive

