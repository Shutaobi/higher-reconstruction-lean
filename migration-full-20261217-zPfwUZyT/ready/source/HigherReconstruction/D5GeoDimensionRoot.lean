import HigherReconstruction.D5GeoArc
import HigherReconstruction.D5GeoFunctorial

/-!
Positive D₅ roots in orthogonal coordinates. The Cartan dot product
uses the five signed moment parameters in the doubled quiver, not
the coordinates of the deformation arc themselves.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Simples
open Weyl GenericDoubleRoot
universe u
variable {K F : Type u} [Field K] [Field F]

def θ : Vec ℕ := ![1,2,2,1,1]

def orthogonal (d : Vec ℕ) : Vec ℤ :=
  ![d 0,(d 1:ℤ)-d 0,(d 2:ℤ)-d 1,(d 3:ℤ)+d 4-d 2,(d 4:ℤ)-d 3]

def e (i : Index) : Vec ℤ := fun j => if i=j then 1 else 0

def positive (d : Vec ℕ) : Prop := ∃ i j : Index, i<j ∧
  (orthogonal d=e i-e j ∨ orthogonal d=e i+e j)

def momentDot (b : Vec F) (d : Vec ℕ) := ∑ i, (d i:F)*momentE b i

def euclidean (b : Vec F) (z : Vec ℤ) := ∑ i, (z i:F)*b i

def sq (d : Vec ℕ) : ℤ :=
  2 * ∑ i, (d i:ℤ)^2 -
    2 * ((d 0:ℤ)*d 1+(d 1:ℤ)*d 2+(d 2:ℤ)*d 3+(d 2:ℤ)*d 4)

theorem orthogonal_injective : Function.Injective orthogonal := by
  intro d g h
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  have d₃ := congrFun h 3
  have d₄ := congrFun h 4
  simp [orthogonal] at a b c d₃ d₄
  funext i
  fin_cases i
  · exact (show d 0=g 0 by omega)
  · exact (show d 1=g 1 by omega)
  · exact (show d 2=g 2 by omega)
  · exact (show d 3=g 3 by omega)
  · exact (show d 4=g 4 by omega)

theorem θ_orthogonal : orthogonal θ=e 0+e 1 := by
  funext i
  fin_cases i <;> decide

theorem θ_positive : positive θ := ⟨0,1,by decide,Or.inr θ_orthogonal⟩

theorem θ_square : sq θ=2 := by decide

theorem θ_sum : ∑ i, θ i=7 := by decide

theorem moment_orthogonal (b : Vec F) (d : Vec ℕ) :
    momentDot b d=euclidean b (orthogonal d) := by
  simp [momentDot,euclidean,Fin.sum_univ_succ,orthogonal,momentE]
  ring

theorem euclidean_e (b : Vec F) (i : Index) : euclidean b (e i)=b i := by
  simp [euclidean,e]

theorem euclidean_plus (b : Vec F) (i j : Index) :
    euclidean b (e i+e j)=b i+b j := by
  rw [← euclidean_e b i,← euclidean_e b j]
  simp [euclidean,add_mul,Finset.sum_add_distrib]

theorem euclidean_minus (b : Vec F) (i j : Index) :
    euclidean b (e i-e j)=b i-b j := by
  rw [← euclidean_e b i,← euclidean_e b j]
  simp [euclidean,sub_mul,Finset.sum_sub_distrib]

end Simples
end HigherReconstruction.D5Contact.Formal.Geometry
