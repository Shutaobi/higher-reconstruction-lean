import HigherReconstruction.PeifferBarBound
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Homogeneous suspended coordinates in degrees −1 and −2

The even basis includes the literal unit; both bases may be infinite.
The grading on letters is the degree *after suspension*.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

variable {A M Λ D C : Type u}
  [Ring A] [Ring Λ] [Algebra k A] [Algebra k Λ]
  [AddCommGroup M] [Module k M] [AddCommGroup D] [Module k D]
  [CommRing C] [Module C M] [SMulCommClass C k M]

open PeifferLinear PeifferBridge

structure Chart (k A M : Type u) [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] where
  E : Type u
  L : Type u
  e : Module.Basis E k A
  l : Module.Basis L k M
  one : E
  unit : e one = 1

def chart (k A M : Type u) [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Nontrivial A] : Chart k A M :=
  let h : LinearIndepOn k id {(1:A)} := LinearIndepOn.singleton k one_ne_zero
  let i := h.extend (Set.subset_univ _)
  let j : i := ⟨1,Module.Basis.subset_extend h (Set.mem_singleton 1)⟩
  ⟨i,_,Module.Basis.extend h,Module.Basis.ofVectorSpace k M,j,Module.Basis.extend_apply_self h j⟩

def InDegree (x : A × M) (q : ℤ) : Prop :=
  (x.1 ≠ 0 → q = -1) ∧ (x.2 ≠ 0 → q = -2)

def twist : (A × M) →ₗ[k] A × M :=
  LinearMap.prod (-LinearMap.fst k A M) (LinearMap.snd k A M)

theorem twist_apply (x : A × M) : twist (k:=k) x = (-x.1,x.2) := rfl

theorem twist_parity (x : A × M) :
    twist (k:=k) x = -TwoTerm.parity x := by simp [twist_apply, TwoTerm.parity]

namespace Chart
variable (P : Chart k A M)
abbrev Idx := P.E ⊕ P.L
def g : P.Idx → ℤ := Sum.elim (fun _ => -1) (fun _ => -2)
def u : P.Idx := .inl P.one
def ev : Letters k P.Idx ≃ₗ[k] (A × M) := (P.e.prod P.l).repr.symm
def elt (i : P.Idx) : A × M := P.ev (Finsupp.single i 1)

theorem two : Two P.g := by rintro (i|i) <;> simp [g]
theorem gu : P.g P.u = -1 := rfl

theorem elt_left (i : P.E) : P.elt (.inl i) = (P.e i,0) := by
  have e : P.elt (.inl i) = (P.e.prod P.l) (.inl i) := by
    unfold elt ev
    rw [← (P.e.prod P.l).repr_self, LinearEquiv.symm_apply_apply]
  rw [e]
  exact Prod.ext (P.e.prod_apply_inl_fst P.l i) (P.e.prod_apply_inl_snd P.l i)

theorem elt_right (i : P.L) : P.elt (.inr i) = (0,P.l i) := by
  have e : P.elt (.inr i) = (P.e.prod P.l) (.inr i) := by
    unfold elt ev
    rw [← (P.e.prod P.l).repr_self, LinearEquiv.symm_apply_apply]
  rw [e]
  exact Prod.ext (P.e.prod_apply_inr_fst P.l i) (P.e.prod_apply_inr_snd P.l i)

theorem elt_unit : P.elt P.u = TwoTerm.unit := by rw [u,elt_left,P.unit];rfl
theorem elt_deg (i : P.Idx) : InDegree (P.elt i) (P.g i) := by
  cases i <;> simp [InDegree,elt_left,elt_right,g]

theorem weight {q : ℤ} {x : A × M} (deg : InDegree x q) :
    ∀ i ∈ (P.ev.symm x).support, P.g i = q := by
  rintro (i|i) hi
  · apply Eq.symm
    apply deg.1
    intro e
    have h := Finsupp.mem_support_iff.mp hi
    simp [ev,e] at h
  · apply Eq.symm
    apply deg.2
    intro e
    have h := Finsupp.mem_support_iff.mp hi
    simp [ev,e] at h

theorem sign (i : P.Idx) :
    koszulSign k (P.g i) • P.elt i = twist (k:=k) (P.elt i) := by
  cases i <;> simp [twist_apply,elt_left,elt_right,koszulSign,g]

theorem sign₂ (i j : P.Idx) :
    koszulSign k (degree P.g [i,j]) = koszulSign k (P.g i) * koszulSign k (P.g j) := by
  simp [degree,koszulSign_add]

end Chart
#print axioms chart
#print axioms Chart.weight
#print axioms Chart.sign
end HigherReconstruction.PeifferBar

