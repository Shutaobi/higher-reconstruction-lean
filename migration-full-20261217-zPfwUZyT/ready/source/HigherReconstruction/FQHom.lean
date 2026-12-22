import HigherReconstruction.FQBuild

/-!
# A nilpotent diagram with identity evaluates the unital completed path algebra
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}



def Full (D : Diagram b S) : Prop := D.E 0 + D.E 1 + D.E 2 + D.E 3 + D.E 4 = 1

theorem full_diagram (I : Ideal R) (b : Weyl.Vec R) : Full (diagram I b) := vtx_one I b

variable (D : Diagram b S) (oneD : Full D) {n : ℕ} (h : Halt D n 1)

theorem full_under {T : Type*} [Ring T] [Algebra R T] (f : S →ₐ[R] T)
    (hD : Full D) : Full (under D f) := by
  have a := congrArg f hD
  simp only [map_add,map_one] at a
  exact a

include oneD in
theorem stage_one (m : ℕ) : stage D (m+1) 1 = 1 := by
  rw [←Moment.one]
  simp only [map_add,stage_vertex]
  exact oneD

def evaluate : Paths R →ₐ[R] S where
  toFun := stage D (n+1)
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := stage_one D oneD n
  map_mul' := stage_mul D h
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,stage_one D oneD,Algebra.algebraMap_eq_smul_one]

include oneD h
theorem eval_e (i : V) : evaluate D oneD h (e i) = D.E i := stage_vertex D n i

theorem eval_arrow (a : Edge) : evaluate D oneD h (arrow a) = D.X a := by
  change stage D (n+1) (arrow a) = _
  rw [←mul_one (arrow a : Paths R),stage_edge,stabilize D h,stage_one D oneD,mul_one]

#print axioms evaluate
#print axioms eval_arrow
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

