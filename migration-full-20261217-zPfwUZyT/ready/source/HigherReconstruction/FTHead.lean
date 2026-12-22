import HigherReconstruction.D5GeoDiagonalHead
import HigherReconstruction.FPComplete

/-!
# Central elements in the moment quotient have a common scalar head at all five vertices
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K] {c : K}


theorem rel_deep {x : Disk.P K} (hx : x ∈ rel (Weyl.diskArc c)) :
    x ∈ level (ideal K) 2 := by
  rw [rel,TwoSidedIdeal.mem_asIdeal] at hx
  refine TwoSidedIdeal.span_induction (p:=fun z _ => z ∈ level (ideal K) 2)
    ?_ (Ideal.zero_mem _) ?_ ?_ ?_ ?_ hx
  · intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact defect_high _ (low c)
  · exact fun _ _ _ _ x y => (level _ 2).add_mem x y
  · exact fun _ _ x => (level _ 2).neg_mem x
  · exact fun a _ _ x => (level _ 2).mul_mem_left a x
  · exact fun a _ _ x => (level _ 2).mul_mem_right a x

theorem closed_deep {x : Disk.P K} (hx : π (ideal K) (Weyl.diskArc c) x = 0) :
    x ∈ F K 2 := by
  obtain ⟨y,hy,e⟩ := (mem_closed _ _ _).mp ((vanish _ _ _).mp hx) 2
  simpa only [sub_add_cancel] using (level (ideal K) 2).add_mem e (rel_deep hy)

def head (x : Disk.P K) (i : V) := PowerSeries.constantCoeff (coeff (R:=Base K) i [] x)

theorem head_edge (x : Disk.P K) (a : Edge)
    (h : Commute (π (ideal K) (Weyl.diskArc c) x) (arr (ideal K) (Weyl.diskArc c) a)) :
    head x (src a) = head x (src (rev a)) := by
  have hx : x*arrow a - arrow a*x ∈ F K 2 := by
    apply closed_deep (c:=c)
    rw [map_sub,map_mul,map_mul,sub_eq_zero]
    exact h
  have e := (F_iff _ _).mp hx (src a) [a] 0 (by simp)
  have l : coeff (R:=Base K) (src a) [a] (x*arrow a) =
      coeff (R:=Base K) (src a) [] x :=
    (Moment.append x (src a) a a []).trans (if_pos ⟨rfl,rfl⟩)
  have r : coeff (R:=Base K) (src a) [a] (arrow a*x) =
      coeff (R:=Base K) (src (rev a)) [] x :=
    (prepend x (src a) a a []).trans (if_pos ⟨rfl,rfl⟩)
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_sub,l,r,map_sub,sub_eq_zero] at e
  exact e

theorem head_equal (x : Disk.P K)
    (h : ∀ a, Commute (π (ideal K) (Weyl.diskArc c) x) (arr (ideal K) (Weyl.diskArc c) a))
    (v : V) : head x v = head x 0 := by
  have h₁ : head x 0 = head x 1 := head_edge _ _ (h u₁)
  have h₂ : head x 1 = head x 2 := head_edge _ _ (h u₂)
  have h₃ : head x 2 = head x 3 := head_edge _ _ (h Edge.plus)
  have h₄ : head x 2 = head x 4 := head_edge _ _ (h Edge.minus)
  fin_cases v <;> simp [←h₁,←h₂,←h₃,←h₄]

#print axioms head_equal
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

