import HigherReconstruction.GJIdeal

/-!
# Every boundary is an arrow-adic limit of actual Jacobian combinations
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

theorem delta_jac (w : List (Tag J)) (h : wtG w = 1) :
    series k J (G.gr.d (delta k w)) ∈ jac (order J) W := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    rw [wt_cons] at h
    rcases x with (a|a)|i
    · change 0 + wtG w = 1 at h
      have hx : delta k [original a] ∈ G.gr.C 0 := word_zero G _ rfl
      change series k J (G.gr.d (delta k (original a :: w))) ∈ _
      rw [←prepend G (original a) w,left_rule G hx,series_product]
      exact (jac_closed (order J) W).left _ _ (series_valid _) (ih (by omega))
    · change 1 + wtG w = 1 at h
      change series k J (G.gr.d (delta k (reverse a :: w))) ∈ _
      rw [←prepend G (reverse a) w,right_rule G (word_zero G w (by omega)) (star_grade G a),series_product,gradient_eq]
      exact (jac_closed (order J) W).right _ _
        (jac_contains (graded (bouquet J) W G.normal) a) (series_valid _)
    · change 2 + wtG w = 1 at h;omega

theorem finite_jac (x : PathArray k J) (hx : x ∈ G.gr.C (-1)) (s : Finset (Y J)) :
    series k J (G.gr.d (∑ i ∈ s, x i • delta k i.arrows)) ∈ jac (order J) W := by
  rw [map_sum,map_sum]
  apply Submodule.sum_mem
  intro p _
  by_cases h : wtG p.arrows = 1
  · rw [map_smul,map_smul]
    exact Submodule.smul_mem _ _ (delta_jac G _ h)
  · have h0 : x p = 0 := by
      apply (G.degree _ _).mp hx p
      change -(wtG p.arrows:ℤ) ≠ -1
      omega
    rw [h0,zero_smul,map_zero,map_zero]
    exact Submodule.zero_mem _

omit [Fintype J] in
theorem partial_eval (x : PathArray k J) (s : Finset (Y J)) (p : Y J) (hp : p ∈ s) :
    (∑ i ∈ s, x i • delta k i.arrows) p = x p := by
  simp [Finset.sum_apply,delta_apply,path_to,hp]

theorem boundary_le_jac : boundaries G ≤ jac (order J) W := by
  intro P hp
  apply (jac_closed (order J) W).closed P (grade_boundary G hp)
  obtain ⟨x,hx,rfl⟩ := (mem_boundary G _).mp hp
  intro n
  choose s hs using G.continuous
  let t := (short J n).biUnion (fun w => s (orig w))
  let y := ∑ i ∈ t, x i • delta k i.arrows
  refine ⟨_,finite_jac G x hx t,?_⟩
  intro w hw
  rw [weightLength]
  change readList k J (series k J (G.gr.d y)) w = readList k J (series k J (G.gr.d x)) w
  rw [read_series,read_series]
  apply hs (orig w) y x
  intro p hp
  exact partial_eval _ _ _ (Finset.mem_biUnion.mpr ⟨w,(short_iff _ _).mpr hw,hp⟩)

theorem boundaries_eq : boundaries G = jac (order J) W :=
  le_antisymm (boundary_le_jac G) (jac_le_boundary G)

#print axioms delta_jac
#print axioms boundary_le_jac
#print axioms boundaries_eq
end HigherReconstruction.PCDual.GZ.Jacobi
