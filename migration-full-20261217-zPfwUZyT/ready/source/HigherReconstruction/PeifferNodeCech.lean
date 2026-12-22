import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The two affine charts of A¹ × Tot O(−2)

Overlap basis s^l u^n t^i, t=b/a, u=a². In the first trivialization
of p*O(j), the second affine chart contributes the monomials
s^l(t²u)^n t^(j−h), h≥0. This is the actual two-chart Čech linear
complex, keeping all three indices and arbitrary finite sums.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u
variable (k : Type u) [Field k]

abbrev Weight := ℕ × ℕ × ℤ
abbrev Poly := ℕ × ℕ × ℕ
def left : Set Weight := {p | 0 ≤ p.2.2}
def right (j : ℤ) : Set Weight := {p | p.2.2 ≤ 2*(p.2.1:ℤ)+j}
def eligible (j : ℤ) : Set Poly := {p | ∃ n : ℕ, (p.2.1:ℤ)+p.2.2 = 2*(n:ℤ)+j}

abbrev Overlap := Weight →₀ k
abbrev L := Finsupp.supported k k left
abbrev R (j : ℤ) := Finsupp.supported k k (right j)

def diff (j : ℤ) : (L k × R k j) →ₗ[k] Overlap k :=
  (L k).subtype.comp (LinearMap.fst _ _ _)-(R k j).subtype.comp (LinearMap.snd _ _ _)

theorem image (j : ℤ) : LinearMap.range (diff k j) = Finsupp.supported k k (left ∪ right j) := by
  rw [Finsupp.supported_union]
  apply le_antisymm
  · rintro _ ⟨⟨a,b⟩,rfl⟩
    exact Submodule.sub_mem _ ((le_sup_left : L k ≤ L k ⊔ R k j) a.property)
      ((le_sup_right : R k j ≤ L k ⊔ R k j) b.property)
  · apply sup_le
    · intro x hx
      exact ⟨(⟨x,hx⟩,0),sub_zero x⟩
    · intro x hx
      exact ⟨(0,-⟨x,hx⟩),by change (0:Overlap k)-(-x)=x;rw [sub_neg_eq_add,zero_add]⟩

theorem cover_iff (j : ℤ) : left ∪ right j = Set.univ ↔ -1 ≤ j := by
  constructor
  · intro h
    have g : (0,0,-1) ∈ left ∪ right j := h.symm ▸ Set.mem_univ _
    change 0 ≤ (-1:ℤ) ∨ -1 ≤ 2*(0:ℤ)+j at g
    omega
  · intro h
    refine Set.eq_univ_of_forall (fun p => ?_)
    change 0 ≤ p.2.2 ∨ p.2.2 ≤ 2*(p.2.1:ℤ)+j
    omega

theorem exact_iff (j : ℤ) : Function.Surjective (diff k j) ↔ -1 ≤ j := by
  rw [←LinearMap.range_eq_top,image,←cover_iff]
  constructor
  · intro h
    refine Set.eq_univ_of_forall (fun p => ?_)
    have g : Finsupp.single p 1 ∈ Finsupp.supported k k (left ∪ right j) := by
      rw [h];exact Submodule.mem_top
    exact (Finsupp.mem_supported k _).mp g (Finsupp.mem_support_iff.mpr (by simp))
  · intro h;rw [h,Finsupp.supported_univ]

abbrev H1 (j : ℤ) := Overlap k ⧸ LinearMap.range (diff k j)

theorem first (j : ℤ) (h : -1 ≤ j) : Subsingleton (H1 k j) := by
  constructor
  intro x y
  obtain ⟨p,rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨q,rfl⟩ := Submodule.mkQ_surjective _ y
  apply sub_eq_zero.mp
  rw [←map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((exact_iff k j).mpr h _)

abbrev H0 (j : ℤ) := LinearMap.ker (diff k j)
abbrev Common (j : ℤ) := Finsupp.supported k k (left ∩ right j)

def diagonal (j : ℤ) : Common k j →ₗ[k] H0 k j where
  toFun x := ⟨(⟨x.val,Finsupp.supported_mono Set.inter_subset_left x.property⟩,
    ⟨x.val,Finsupp.supported_mono Set.inter_subset_right x.property⟩),sub_self x.val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bij (j : ℤ) : Function.Bijective (diagonal k j) := by
  constructor
  · intro x y h
    exact Subtype.ext (congrArg (fun z : H0 k j => z.val.1.val) h)
  · rintro ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,g⟩
    change x-y=0 at g
    obtain rfl := sub_eq_zero.mp g
    exact ⟨⟨x,by rw [Common,Finsupp.supported_inter];exact ⟨hx,hy⟩⟩,rfl⟩

#print axioms first
#print axioms bij
end HigherReconstruction.ResidueDual.Node.Cech
