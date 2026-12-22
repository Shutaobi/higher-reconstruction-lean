import HigherReconstruction.QDGround
import HigherReconstruction.QDFactor

/-!
# Deletion by eliminating the lowest remaining h-count

This direction of elimination is deliberately different from the
associated-graded comparison for h-invariance. The internal differential
preserves h-count, so it cannot spoil any lower count already eliminated.
Every homogeneous residual in degree n vanishes in weights q>−n.
There is no infinite perturbation or uniform convergence hypothesis.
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

namespace Pieces
variable {P Q : Pieces k}

namespace Cuts
variable (a : Cuts P)


/-- Algebraic exactness for the insertion part on discrete tests. -/
def InnerExact : Prop :=
  ∀ q x, (a.next (q+1)).e x = 0 → ∃ y, (a.next q).e y = x

theorem fill_at (h : a.InnerExact) {n : ℤ} {x : P.Total} (hx : x∈P.grade n)
    (hz : a.faces.d x = 0) (hk : a.project.f x = 0) (q : ℕ) (hprev : ∀ i, i<q → x i=0) :
    ∃ v ∈ (P.term (q+1)).C (n-1), a.faces.δ q v = x q := by
  apply (a.next q).factor (hx q)
  intro z he
  cases q with
  | zero => exact LinearMap.congr_fun hk (⟨z,he⟩ : a.ground)
  | succ i =>
    have hδ : a.faces.δ i (x (i+1)) = 0 := by
      have h₁ := congrFun hz i
      rw [Faces.d_apply,hprev i (Nat.lt_succ_self i),map_zero,zero_add] at h₁
      exact h₁
    obtain ⟨y,rfl⟩ := h i z he
    exact LinearMap.congr_fun hδ y

theorem singleton_lower (q : ℕ) (v : P.At (q+1)) (i : ℕ) (hi : i<q) :
    a.faces.d (Pi.single (q+1) v) i = 0 := by
  rw [Faces.d_apply,Pi.single_eq_of_ne (show i≠q+1 by omega),
    Pi.single_eq_of_ne (show i+1≠q+1 by omega),map_zero,map_zero,add_zero]

theorem singleton_lead (q : ℕ) (v : P.At (q+1)) :
    a.faces.d (Pi.single (q+1) v) q = a.faces.δ q v := by
  rw [Faces.d_apply,Pi.single_eq_of_ne (show q≠q+1 by omega),
    Pi.single_eq_same,map_zero,zero_add]

theorem residue_grade {n : ℤ} {x y : P.Total} (hx : x∈P.grade n) (hy : y∈P.grade (n-1)) :
    x - a.faces.d y ∈ P.grade n := by
  apply (P.grade n).sub_mem hx
  have h : a.faces.d y ∈ P.grade (n-1+1) := a.faces.total.shift hy
  simpa using h

theorem partial_fill (h : a.InnerExact) {n : ℤ} {x : P.Total} (hx : x∈P.grade n)
    (hz : a.faces.d x = 0) (hk : a.project.f x = 0) (q : ℕ) :
    ∃ y ∈ P.grade (n-1), y 0=0 ∧ ∀ i, i<q → a.faces.d y i=x i := by
  induction q with
  | zero => exact ⟨0,(P.grade _).zero_mem,rfl,fun _ hi => False.elim (by omega)⟩
  | succ q ih =>
    obtain ⟨y,hy,hy0,he⟩ := ih
    have hp : a.project.f y = 0 := by rw [projection,hy0,map_zero]
    have hz' : a.faces.d (x - a.faces.d y) = 0 := by
      rw [map_sub,hz,a.faces.square,sub_zero]
    have hk' : a.project.f (x - a.faces.d y) = 0 := by
      change a.project.f (x - a.faces.total.d y) = 0
      rw [map_sub,hk,a.project.comm,hp,map_zero,sub_zero]
    have hlo : ∀ i, i<q → (x - a.faces.d y) i = 0 := by
      intro i hi;rw [Pi.sub_apply,he i hi,sub_self]
    obtain ⟨v,hv,hv'⟩ := a.fill_at h (a.residue_grade hx hy) hz' hk' q hlo
    refine ⟨y + Pi.single (q+1) v,(P.grade _).add_mem hy (single_grade (q+1) hv),?_,?_⟩
    · rw [Pi.add_apply,hy0,Pi.single_eq_of_ne (show 0≠q+1 by omega),add_zero]
    · intro i hi
      rw [map_add,Pi.add_apply]
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hlt
      · rw [a.singleton_lead,hv',Pi.sub_apply,add_sub_cancel]
      · rw [a.singleton_lower q v i hlt,add_zero,he i hlt]

theorem kernel_acyclic (h : a.InnerExact) {n : ℤ} {x : P.Total} (hx : x∈P.grade n)
    (hz : a.faces.d x = 0) (hk : a.project.f x = 0) :
    ∃ y ∈ P.grade (n-1), a.project.f y = 0 ∧ a.faces.d y = x := by
  obtain ⟨y,hy,hy0,he⟩ := a.partial_fill h hx hz hk ((-n).toNat+1)
  refine ⟨y,hy,by rw [projection,hy0,map_zero],?_⟩
  funext i
  rcases lt_or_ge i ((-n).toNat+1) with hi|hi
  · exact he i hi
  · have hr := P.exhaust n (a.residue_grade hx hy) i hi
    exact (sub_eq_zero.mp hr).symm

theorem deletion (h : a.InnerExact) : QuasiIso a.project := by
  apply ConeExact.quasiIso
  intro n x z hx hz hdx hdz
  obtain ⟨u,hu,he⟩ := a.onto hz
  have hg := (a.faces.total.C (n+1)).sub_mem hx (a.faces.total.shift hu)
  have hd : a.faces.total.d (x - a.faces.total.d u) = 0 := by
    rw [map_sub,hdx,a.faces.total.sq,sub_zero]
  have hp : a.project.f (x - a.faces.total.d u) = 0 := by
    rw [map_sub,a.project.comm,he,hdz,sub_self]
  obtain ⟨y,hy,hy0,hy'⟩ := a.kernel_acyclic h (n:=n+1) hg hd hp
  rw [add_sub_cancel_right] at hy
  refine ⟨y+u,0,(P.grade n).add_mem hy hu,(a.survivor.C _).zero_mem,?_,?_⟩
  · change x = a.faces.d (y+u)
    rw [map_add,hy']
    exact (sub_add_cancel x (a.faces.d u)).symm
  · rw [map_add,hy0,he,map_zero,zero_add,add_zero]

#print axioms deletion
#print axioms kernel_acyclic
end Cuts
end Pieces
end HigherReconstruction.PCDual

