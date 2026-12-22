import HigherReconstruction.D5GeoMOVPolynomialInput
import HigherReconstruction.D5GeoEdgePair
import HigherReconstruction.D5GeoDimensionRoot

/-! The integer matrix used in MOV is the adjacency of the actual finite
marked D₅ arrows, with the source permutation and Coxeter shift. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.MOV
open scoped BigOperators
open Edge

def doubled : Fin 8 → Edge :=
  ![u₁,u₂,Edge.plus,Edge.minus,v₁,v₂,qplus,qminus]

theorem adjacent_marked (x : V → ℤ) (j : V) :
    adjacent x j = ∑ a : Fin 8, if src (doubled a) = j then x (src (rev (doubled a))) else 0 := by
  fin_cases j <;> simp [adjacent,doubled,Fin.sum_univ_succ,src,rev]
  all_goals abel

theorem reflect_marked (i : V) : reflect i = Equiv.swap (3 : V) 4 i := by
  fin_cases i <;> decide

theorem coxeter_height : (1 + ∑ i, Simples.θ i) = 8 := by rw [Simples.θ_sum]

universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]

theorem zero_commutator_relation (D : Diagram (0 : Weyl.Vec K) B) :
    moment D.X = 0 := by
  have h₀ : D.X u₁ * D.X v₁ = 0 := by simpa using D.first
  have h₁ : D.X u₂ * D.X v₂ - D.X v₁ * D.X u₁ = 0 := by simpa using D.second
  have h₂ : D.X Edge.plus * D.X qplus + D.X Edge.minus * D.X qminus -
      D.X v₂ * D.X u₂ = 0 := by simpa using D.fork
  have h₃ : D.X qplus * D.X Edge.plus = 0 := by simpa using D.pos
  have h₄ : D.X qminus * D.X Edge.minus = 0 := by simpa using D.neg
  calc
    _ = (D.X u₁ * D.X v₁) + (D.X u₂ * D.X v₂ - D.X v₁ * D.X u₁) +
        (D.X Edge.plus * D.X qplus + D.X Edge.minus * D.X qminus - D.X v₂ * D.X u₂) -
        D.X qplus * D.X Edge.plus - D.X qminus * D.X Edge.minus := by
      simp only [moment,oriented,rev,bracket]
      abel
    _ = _ := by rw [h₀,h₁,h₂,h₃,h₄]; simp

#print axioms zero_commutator_relation
#print axioms adjacent_marked
#print axioms reflect_marked
#print axioms coxeter_height
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.MOV
