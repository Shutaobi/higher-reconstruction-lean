import HigherReconstruction.D5GeoCentre

/-! # Projecting commutators to diagonal blocks -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

def bracket {S : Type*} [Ring S] (x y : S) := x*y-y*x

theorem bracket_prod {S : Type*} [Ring S] (x y z : S) :
    bracket (x*y) z = bracket x (y*z) + bracket y (z*x) := by
  simp only [bracket,mul_assoc]
  abel

namespace Diagram
variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
  {b : Weyl.Vec R} (D : Diagram b S)

def slice (i j : V) : S →ₗ[R] S where
  toFun x := D.E i * x * D.E j
  map_add' _ _ := by simp only [mul_add,add_mul]
  map_smul' _ _ := by simp only [mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

def proj : S →ₗ[R] S := ∑ i : V, D.slice i i

theorem proj_apply (x : S) : D.proj x = ∑ i, D.E i * x * D.E i := by
  rw [proj,LinearMap.sum_apply];rfl

theorem proj_at (i : V) (x : S) (l : D.E i*x=x) :
    D.proj x = x*D.E i := by
  rw [D.proj_apply,Finset.sum_eq_single i]
  · rw [l]
  · intro j _ h
    rw [← l,← mul_assoc,D.ortho,if_neg h,zero_mul,zero_mul]
  · simp

theorem at_proj (i : V) (x : S) (r : x*D.E i=x) :
    D.proj x = D.E i*x := by
  rw [D.proj_apply,Finset.sum_eq_single i]
  · rw [mul_assoc,r]
  · intro j _ h
    rw [mul_assoc,← r,mul_assoc x,D.ortho,if_neg (Ne.symm h),mul_zero,mul_zero]
  · simp

theorem proj_vtx (i : V) (x : S) : D.proj (bracket (D.E i) x) = 0 := by
  rw [bracket,map_sub,D.proj_at i _ (by rw [← mul_assoc,D.idem]),
    D.at_proj i _ (by rw [mul_assoc,D.idem]),mul_assoc,sub_self]

def coeffBlock (a : Edge) : S →ₗ[R] S := D.slice (src (rev a)) (src a)

theorem block_left (a : Edge) (x : S) : D.E (src (rev a)) * D.coeffBlock a x = D.coeffBlock a x := by
  change _ * (_ * x * _) = _
  rw [← mul_assoc,← mul_assoc,D.idem]; rfl

theorem block_right (a : Edge) (x : S) : D.coeffBlock a x * D.E (src a) = D.coeffBlock a x := by
  change _ * x * _ * _ = _
  rw [mul_assoc,D.idem];rfl

theorem proj_bracket (a : Edge) (x : S) :
    D.proj (bracket (D.X a) x) = bracket (D.X a) (D.coeffBlock a x) := by
  rw [bracket,map_sub,D.proj_at (src a) _ (by rw [← mul_assoc,D.source]),
    D.at_proj (src (rev a)) _ (by rw [mul_assoc,D.target])]
  change _ = D.X a * (D.E (src (rev a)) * x * D.E (src a)) -
    D.E (src (rev a)) * x * D.E (src a) * D.X a
  rw [← mul_assoc (D.X a),← mul_assoc (D.X a),D.target,
    mul_assoc _ (D.E (src a)),D.source,mul_assoc (D.E _)]

theorem proj_Evalue (w : Weyl.Vec (Subalgebra.center R S)) :
    D.proj (D.Evalue w) = D.Evalue w := by
  have h (c : Subalgebra.center R S) (i : V) : D.proj ((c:S)*D.E i) = (c:S)*D.E i := by
    rw [D.at_proj i _ (by rw [mul_assoc,D.idem]),← mul_assoc,
      Subalgebra.mem_center_iff.mp c.property,mul_assoc,D.idem]
  simp only [Evalue,diagZ,map_add,h]

end Diagram

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
