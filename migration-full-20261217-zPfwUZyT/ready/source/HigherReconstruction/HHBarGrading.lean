import Mathlib.Algebra.DirectSum.Module
import HigherReconstruction.HHBarKResolution

/-!
# §4: the coordinate grading really is an internal direct sum

The weights on Q and on the normalized quotient were used for checking
homogeneity. Here explicit projections additionally show that every
element is a finite sum of components of different weights, uniquely.
This rules out a completion or overlapping-filtration reading.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable (P)

theorem internal_of_weight_projection (V : ℤ → Submodule k X) (proj : ℤ → X →ₗ[k] X)
    (spans : (⨆ i, V i) = ⊤)
    (hit : ∀ i x, x ∈ V i → proj i x = x)
    (miss : ∀ i j, j ≠ i → ∀ x ∈ V j, proj i x = 0) :
    DirectSum.IsInternal V := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top V).mpr ⟨?_,spans⟩
  intro i
  apply Submodule.disjoint_def.mpr
  intro x hx hx'
  have h : (⨆ j, ⨆ (_ : j ≠ i), V j) ≤ LinearMap.ker (proj i) :=
    iSup_le fun j => iSup_le fun ne => fun y hy => miss i j ne y hy
  exact (hit i x hx).symm.trans (show proj i x = 0 from h hx')

namespace DGSide

def weight (j : ℤ) : Submodule k Q :=
  Submodule.span k {x | ∃ a : A, M.g a+1=j ∧ x=P.unsuspend (Finsupp.single a 1)}

noncomputable def project (j : ℤ) : Q →ₗ[k] Q :=
  (Finsupp.linearCombination k (fun a => if M.g a+1=j then
    P.unsuspend (Finsupp.single a 1) else 0)).comp P.unsuspend.symm.toLinearMap

theorem project_atom (i : ℤ) (a : A) :
    P.project i (P.unsuspend (Finsupp.single a 1)) =
      if M.g a+1=i then P.unsuspend (Finsupp.single a 1) else 0 := by
  rw [project,LinearMap.comp_apply,LinearEquiv.coe_coe,P.unsuspend.symm_apply_apply,
    Finsupp.linearCombination_single,one_smul]

theorem atom_weight (a : A) : P.unsuspend (Finsupp.single a 1) ∈ P.weight (M.g a+1) :=
  Submodule.subset_span ⟨a,rfl,rfl⟩

theorem one_weight : (1:Q) ∈ P.weight 0 := by
  simpa only [P.one,M.unitGrade,neg_add_cancel] using P.atom_weight M.u

theorem weight_spans : (⨆ i, P.weight i) = ⊤ := by
  let L := ⨆ i, P.weight i
  have h : L.mkQ = 0 := by
    apply dg_ext P
    intro a
    rw [LinearMap.zero_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact (le_iSup P.weight _) (P.atom_weight a)
  apply top_unique
  intro x _
  rw [← Submodule.Quotient.mk_eq_zero]
  exact LinearMap.congr_fun h x

theorem internal : DirectSum.IsInternal P.weight := by
  apply internal_of_weight_projection P.weight P.project P.weight_spans
  · intro i x hx
    have h : P.weight i ≤ LinearMap.ker (P.project i - LinearMap.id) := by
      apply Submodule.span_le.mpr
      rintro x ⟨a,ha,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,
        project_atom,if_pos ha,sub_self]
    exact sub_eq_zero.mp (show P.project i x - x = 0 from h hx)
  · intro i j ne x hx
    have h : P.weight j ≤ LinearMap.ker (P.project i) := by
      apply Submodule.span_le.mpr
      rintro x ⟨a,ha,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker,project_atom,if_neg (by omega)]
    exact h hx

theorem weight_vec (x : Letters k A) (j : ℤ) (hx : ∀ a ∈ x.support, M.g a+1=j) :
    P.unsuspend x ∈ P.weight j := by
  have e : x = x.sum (fun a r => r • Finsupp.single a 1) := by
    simp only [Finsupp.smul_single', mul_one, Finsupp.sum_single]
  rw [e,map_finsuppSum,Finsupp.sum]
  apply Submodule.sum_mem
  intro a ha
  rw [map_smul,← hx a ha]
  exact Submodule.smul_mem _ _ (P.atom_weight a)

theorem dQ_grade {j : ℤ} {x : Q} (hx : x ∈ P.weight j) : P.dQ x ∈ P.weight (j+1) := by
  have h : P.weight j ≤ (P.weight (j+1)).comap P.dQ := by
    apply Submodule.span_le.mpr
    rintro y ⟨a,ha,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,dQ_apply,Model.d₁,unary_single]
    apply Submodule.neg_mem
    apply P.weight_vec
    intro b hb
    have hg := M.grade [a] (by simp) b hb
    simp only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hg
    omega
  exact h hx

theorem mul_grade {i j : ℤ} {x y : Q} (hx : x ∈ P.weight i) (hy : y ∈ P.weight j) :
    x*y ∈ P.weight (i+j) := by
  have atom (a : A) (ha : M.g a+1=i) :
      P.weight j ≤ (P.weight (i+j)).comap (LinearMap.mul k Q (P.unsuspend (Finsupp.single a 1))) := by
    apply Submodule.span_le.mpr
    rintro z ⟨b,hb,rfl⟩
    have e : P.unsuspend (Finsupp.single a 1) * P.unsuspend (Finsupp.single b 1) =
        koszulSign k (M.g a) • P.unsuspend (M.m [a,b]) := by
      rw [P.binary,sign_smul_involutive]
    change P.unsuspend (Finsupp.single a 1) * P.unsuspend (Finsupp.single b 1) ∈ P.weight (i+j)
    rw [e]
    apply Submodule.smul_mem
    apply P.weight_vec
    intro c hc
    have hg := M.grade [a,b] (by simp) c hc
    simp only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hg
    omega
  have h : P.weight i ≤ (P.weight (i+j)).comap ((LinearMap.mul k Q).flip y) := by
    apply Submodule.span_le.mpr
    rintro z ⟨a,ha,rfl⟩
    exact atom a ha hy
  exact h hx

theorem dQ_leibniz {i : ℤ} {x : Q} (hx : x ∈ P.weight i) (y : Q) :
    P.dQ (x*y) = P.dQ x * y + koszulSign k i • (x * P.dQ y) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    rw [dQ_product_right,ha]
  | zero => simp
  | add x z _ _ lx lz =>
    simp only [add_mul,map_add,lx,lz,smul_add]
    abel
  | smul c x _ h =>
    rw [smul_mul_assoc,map_smul,h,smul_add,map_smul,smul_mul_assoc,smul_mul_assoc,smul_comm c]

theorem proj_weight {i : ℤ} {x : Q} (hi : i ≠ 0) (hx : x ∈ P.weight i) : P.π x = 0 := by
  have h : P.weight i ≤ LinearMap.ker P.π.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro z ⟨a,ha,rfl⟩
    exact (P.proj _).trans (M.projGrade a (by omega))
  exact h hx

theorem nonpositive {i : ℤ} (hi : 0 < i) : P.weight i = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro z ⟨a,ha,_⟩
  have h := M.nonpos a
  omega

end DGSide

#print axioms DGSide.internal
#print axioms DGSide.dQ_grade
#print axioms DGSide.mul_grade
#print axioms DGSide.dQ_leibniz
end HigherReconstruction.HHBarMap

