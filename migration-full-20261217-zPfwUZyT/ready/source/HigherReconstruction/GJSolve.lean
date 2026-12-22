import HigherReconstruction.GJRows
import HigherReconstruction.GJRead

/-!
# Closure of the image of the genuine degree −1 Ginzburg differential
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

variable [Fintype J] {W : Series k J} (G : Gamma (bouquet J) W)

def boundaries : Submodule k (Series k J) :=
  (G.gr.C (-1)).map ((series k J).comp G.gr.d)

theorem mem_boundary (P : Series k J) :
    P ∈ boundaries G ↔ ∃ b ∈ G.gr.C (-1), series k J (G.gr.d b) = P := Iff.rfl

theorem grade_boundary {P : Series k J} (hp : P ∈ boundaries G) : Valid P := by
  obtain ⟨b,_,rfl⟩ := (mem_boundary G _).mp hp
  exact series_valid _

def select (k J : Type u) [Field k] : Module.End k (PathArray k J) := slice (graph J) k (-1)

omit [Fintype J] in
theorem select_apply (x : PathArray k J) (p : Y J) :
    select k J x p = if -(wtG p.arrows:ℤ) = -1 then x p else 0 := by
  change (if -(wtG p.arrows:ℤ) = -1 then
    (LinearMap.proj p : PathArray k J →ₗ[k] k) else 0) x = _
  split <;> rfl

theorem select_mem (x : PathArray k J) : select k J x ∈ G.gr.C (-1) := by
  apply (G.degree _ _).mpr
  intro p hp
  change -(wtG p.arrows:ℤ) ≠ -1 at hp
  rw [select_apply,if_neg hp]

theorem select_eq {x : PathArray k J} (hx : x ∈ G.gr.C (-1)) : select k J x = x := by
  funext p
  rw [select_apply]
  split
  · rfl
  · next h => exact ((G.degree _ _).mp hx p h).symm

def equations : PathArray k J →ₗ[k] (List J → k) :=
  (coeff k J).comp (G.gr.d.comp (select k J))

theorem equations_finite : FiniteRows (equations G) := by
  intro w
  obtain ⟨s,hs⟩ := G.continuous (orig w)
  refine ⟨s,?_⟩
  intro x y h
  apply hs (select k J x) (select k J y)
  intro i hi
  rw [select_apply,select_apply,h i hi]

theorem image_closed (P : Series k J) (hp : Valid P) (ha : ArrowApprox (order J) (boundaries G) P) :
    P ∈ boundaries G := by
  have h : ∀ s : Finset (List J), ∃ x, ∀ i ∈ s, equations G x i = readList k J P i := by
    intro s
    obtain ⟨Q,hq,he⟩ := ha (s.sup List.length + 1)
    obtain ⟨b,hb,rfl⟩ := (mem_boundary G _).mp hq
    refine ⟨b,?_⟩
    intro w hw
    have hlt : w.length < s.sup List.length + 1 := Nat.lt_succ_of_le (Finset.le_sup hw)
    have eq := he w hlt
    rw [weightLength] at eq
    rw [equations,LinearMap.comp_apply,LinearMap.comp_apply,select_eq G hb,
        ←read_series]
    exact eq
  obtain ⟨x,hx⟩ := closed_image (equations_finite G) (readList k J P) h
  apply (mem_boundary G _).mpr
  refine ⟨select k J x,select_mem G _,eq_of_read (series_valid _) hp ?_⟩
  rw [read_series]
  exact hx

#print axioms equations_finite
#print axioms image_closed
end HigherReconstruction.PCDual.GZ.Jacobi
