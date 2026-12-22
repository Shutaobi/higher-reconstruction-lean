import HigherReconstruction.D5GeoMOVSpaces

/-!
Recover the *integral* dimension matrix, not a matrix modulo char k.
Equation uses D(1)(2I-L) = I + P, by right multiplication in MOV's
displayed order.  We also verify the convention with the Cartan matrix
on the left used in the text.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Moment
namespace MOV
universe u
variable {K P : Type u} [Field K] [Ring P] [Algebra K P] {b : Weyl.Vec K} (D : Diagram b P)

def reflect : V → V := ![0,1,2,4,3]

def adjacent (x : V → ℤ) : V → ℤ := ![x 1,x 0+x 2,x 1+x 3+x 4,x 2,x 2]

def Equation (d : V → V → ℕ) : Prop :=
  ∀ i j, 2*(d i j : ℤ) - adjacent (fun r => (d i r : ℤ)) j =
    (if i=j then 1 else 0)+(if i=reflect j then 1 else 0)

def table : V → V → ℕ :=
  ![![2,2,2,1,1], ![2,4,4,2,2], ![2,4,6,3,3], ![1,2,3,2,2], ![1,2,3,2,2]]

theorem solve : Equation table := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem solve_left : Equation (fun i j => table j i) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem separate (x : V → ℤ) (hx : ∀ i, 2*x i = adjacent x i) : ∀ i, x i = 0 := by
  have h₀ : 2*x 0=x 1 := hx 0
  have h₁ : 2*x 1=x 0+x 2 := hx 1
  have h₂ : 2*x 2=x 1+x 3+x 4 := hx 2
  have h₃ : 2*x 3=x 2 := hx 3
  have h₄ : 2*x 4=x 2 := hx 4
  have a : x 0 = 0 := by omega
  have b : x 1 = 0 := by omega
  have c : x 2 = 0 := by omega
  have d : x 3 = 0 := by omega
  have e : x 4 = 0 := by omega
  intro i
  fin_cases i <;> assumption

theorem adjacent_sub (x y : V → ℤ) (j : V) :
    adjacent (fun i => x i-y i) j = adjacent x j - adjacent y j := by
  fin_cases j <;> simp [adjacent] <;> abel

theorem determine {d : V → V → ℕ} (eq : Equation d) : d=table := by
  funext i j
  have h : ∀ l, 2*((d i l : ℤ)-table i l) =
      adjacent (fun r => (d i r : ℤ)-table i r) l := by
    intro l
    rw [adjacent_sub (fun r => (d i r : ℤ)) (fun r => (table i r : ℤ))]
    have h' := (eq i l).trans (solve i l).symm
    omega
  have h' := separate (fun l => (d i l : ℤ)-table i l) h j
  omega

theorem bivalent (d : V → V → ℕ) (eq : Equation d) (i : V)
    (h : d i i = d 1 1) : i = 1 := by
  rw [determine eq] at h
  fin_cases i <;> first | rfl | exact False.elim ((by decide : ¬ _) h)

theorem counts [Module.Finite K P] (one : ∑ i, D.E i=1) (eq : Equation (dim D)) :
    Module.finrank K P = 60 ∧ Module.finrank K (row D 1) = 14 ∧
    Module.finrank K (col D 1) = 14 := by
  rw [total D one,row_sum D one,col_sum D one,determine eq]
  simp [Fin.sum_univ_succ,table]

end MOV
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
