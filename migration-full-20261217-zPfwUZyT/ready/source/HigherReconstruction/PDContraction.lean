import HigherReconstruction.PDArrow

/-!
# Linear splitting of the exact test complex

No topological splitting is posited. We prove contraction over a field
from annihilation of test cycles by dual cocycles, then dualize.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

namespace Discrete
variable (A : Discrete k V)

def Annihilation : Prop :=
  ∀ n, ∀ l ∈ A.pc.C n, A.pc.d l = 0 → ∀ z ∈ A.C n, A.d z = 0 → l z = 0

def Exact : Prop :=
  ∀ n, ∀ z ∈ A.C n, A.d z = 0 → ∃ y ∈ A.C (n+1), A.d y = z

theorem exact_of_annihilation (ha : A.Annihilation) : A.Exact := by
  intro n z hz he
  change z ∈ (A.C (n+1)).map A.d
  apply separates; intro l h
  have hc : A.pc.d (transpose (A.proj n) l) = 0 := by
    ext x
    change l (A.proj n (A.d x)) = 0
    rw [A.proj_d]
    exact h _ ⟨_,A.image _ _,rfl⟩
  have hh := ha n _ (A.restrict_mem n l) hc z hz he
  rwa [transpose_apply,A.proj_same hz] at hh

theorem section_piece (ha : A.Exact) (n : ℤ) :
    ∃ t : ↥(A.C n) →ₗ[k] V, (∀ x, t x ∈ A.C (n+1)) ∧
      ∀ x, A.d x.val = 0 → A.d (t x) = x.val := by
  let p := A.d.comp (A.C (n+1)).subtype
  obtain ⟨s,hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  obtain ⟨l,hl⟩ := s.exists_extend
  refine ⟨(A.C (n+1)).subtype.comp (l.comp (A.C n).subtype),
    fun x => (l x.val).property, ?_⟩
  intro x hx
  change p (l x.val) = x.val
  obtain ⟨y,hy,he⟩ := ha n x.val x.property hx
  let z : LinearMap.range p := ⟨x.val,⟨y,hy⟩,he⟩
  have hl' : l x.val = s z := LinearMap.congr_fun hl z
  rw [hl']
  exact congrArg (fun w : LinearMap.range p => w.val) (LinearMap.congr_fun hs z)

theorem exists_section (ha : A.Exact) :
    ∃ t : Module.End k V, (∀ n, ∀ x ∈ A.C n, t x ∈ A.C (n+1)) ∧
      ∀ n, ∀ x ∈ A.C n, A.d x = 0 → A.d (t x) = x := by
  choose s hs he using A.section_piece ha
  refine ⟨A.assemble s,?_,?_⟩
  · intro n x hx; rw [A.assemble_piece s n ⟨x,hx⟩]; exact hs _ _
  · intro n x hx hz; rw [A.assemble_piece s n ⟨x,hx⟩]; exact he _ _ hz

structure Contraction where
  H : Module.End k V
  graded : ∀ {n x}, x ∈ A.C n → H x ∈ A.C (n+1)
  hom : ∀ x, A.d (H x) + H (A.d x) = x

theorem contract (ha : A.Exact) : Nonempty A.Contraction := by
  obtain ⟨t,ht,he⟩ := A.exists_section ha
  let H := t.comp (LinearMap.id - t.comp A.d)
  have hh (x : V) : H x = t (x - t (A.d x)) := rfl
  refine ⟨⟨H,?_,?_⟩⟩
  · intro n x hx
    apply ht
    exact (A.C n).sub_mem hx (by simpa using ht _ _ (A.shift hx))
  · refine A.generate (fun x => A.d (H x) + H (A.d x) = x)
      (by simp only [map_zero,zero_add]) ?_ ?_
    · intro x y hx hy
      simp only [map_add,add_add_add_comm (A.d (H x)) (A.d (H y)) _ _,hx,hy]
    · intro n x hx
      have hz : x - t (A.d x) ∈ A.C n :=
        (A.C n).sub_mem hx (by simpa using ht _ _ (A.shift hx))
      have hd : A.d (x - t (A.d x)) = 0 := by
        rw [map_sub,he _ _ (A.shift hx) (A.sq x),sub_self]
      rw [hh,hh,A.sq,map_zero,sub_zero,he n _ hz hd,sub_add_cancel]

#print axioms exact_of_annihilation
#print axioms exists_section
#print axioms contract
end Discrete
end HigherReconstruction.PCDual

