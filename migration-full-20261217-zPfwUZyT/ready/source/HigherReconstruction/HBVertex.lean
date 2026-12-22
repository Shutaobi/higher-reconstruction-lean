import HigherReconstruction.HBAtlas

/-!
# The actual nonfree summands agree with the marked clipped projections
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R Γ P Q M : Type u} [CommRing R] [Ring Γ] [Algebra R Γ]
  [Ring P] [Algebra R P] [AddCommGroup Q] [Module R Q] [AddCommGroup M] [Module R M]
set_option maxHeartbeats 1300000

open FiniteQuotient FiniteQuotient.Standard
namespace Atlas
variable (D : Atlas R Γ M)



abbrev e := D.v none
abbrev vertex (j : Tag) := D.v (some j)
abbrev mark (j : Tag) := clip (D.u (D.vertex j))

theorem e_self : D.e * D.e = D.e := by simp [e,D.ortho]
theorem right_orthogonal (j : Tag) : D.vertex j * D.e = 0 := by
  simp [e,vertex,D.ortho]
theorem left_orthogonal (j : Tag) : D.e * D.vertex j = 0 := by
  simp [e,vertex,D.ortho]
theorem orthogonal (j k : Tag) :
    D.vertex j * D.vertex k = if j=k then D.vertex j else 0 := by
  simp [vertex,D.ortho]
theorem vertex_sum : ∑ j, D.vertex j = 1 - D.e := by
  rw [eq_sub_iff_add_eq,add_comm]
  exact D.total

theorem placed (x : M) : (1-D.e)*D.place x*D.e = D.place x :=
  (D.place_read (D.place x)).symm.trans (congrArg D.place (D.read_place x))

theorem on_right (x : M) : D.place x * D.e = D.place x := by
  calc
    _ = ((1-D.e)*D.place x*D.e)*D.e := by rw [D.placed]
    _ = (1-D.e)*D.place x*D.e := by rw [mul_assoc,D.e_self]
    _ = _ := D.placed x

theorem on_left (x : M) : (1-D.e) * D.place x = D.place x := by
  calc
    _ = (1-D.e)*(D.place x*D.e) := by rw [D.on_right]
    _ = D.place x := by rw [←mul_assoc,D.placed]

theorem on_mark (j : Tag) (x : M) :
    D.place (D.mark j x) = D.vertex j * D.place x := by
  have h : D.read (D.vertex j * D.place x) = D.mark j x := by
    change (D.u (D.vertex j * D.place x) (1,0)).2 = (D.u (D.vertex j) (0,x)).2
    rw [map_mul,Module.End.mul_apply,D.place_on]
    simp
  rw [←h,D.place_read,←mul_assoc,sub_mul,one_mul]
  change (D.vertex j - D.e * D.vertex j) * D.place x * D.e = _
  rw [D.left_orthogonal,sub_zero,mul_assoc,D.on_right]

theorem projected (j : Tag) (x : M) :
    D.vertex j * D.place (D.mark j x) * D.e = D.place (D.mark j x) := by
  rw [D.on_mark,←mul_assoc,D.orthogonal,if_pos rfl,mul_assoc,D.on_right]

theorem split (x : M) : ∑ j, D.mark j x = x := by
  apply D.place_injective
  rw [map_sum]
  simp_rw [D.on_mark]
  rw [←Finset.sum_mul,D.vertex_sum,D.on_left]

#print axioms on_mark
#print axioms split

end Atlas
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

