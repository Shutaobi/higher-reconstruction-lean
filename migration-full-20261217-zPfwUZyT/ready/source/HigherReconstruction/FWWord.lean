import HigherReconstruction.FWDiagram

/-!
# Length twelve words in the deformed algebra reduce to shorter paths
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length
open Edge Vanish
universe u
variable {R B : Type u} [CommRing R] [Ring B] [Algebra R B] {b : Weyl.Vec R} (D : Diagram b B)


theorem action (w : List Edge) (x : Seq D) :
    ∃ y : Seq D, (w.map (leading D).X).prod (cls D x) = cls D y ∧
      ∀ n : ℕ, (y (n+w.length) : B) = (w.map D.X).prod * (x n : B) := by
  induction w with
  | nil => exact ⟨x,rfl,fun _ => (one_mul _).symm⟩
  | cons a w ih =>
    obtain ⟨y,eq,hy⟩ := ih
    refine ⟨rise D a y,?_,?_⟩
    · rw [List.map_cons,List.prod_cons,Module.End.mul_apply,eq]
      rfl
    · intro n
      rw [List.length_cons,Nat.add_succ,List.map_cons,List.prod_cons,mul_assoc,←hy n]
      rfl

theorem shorten (i : V) {w : List Edge} {n : ℕ} (e : w.length = n+1)
    (l : 12 ≤ w.length) : path D i w ∈ layer D n := by
  let x : Seq D := fun j => ⟨D.E i,vertex_mem D j i⟩
  obtain ⟨y,eq,hy⟩ := action D w x
  have h := centered (leading D) (fun _ => map_zero _)
  rw [nilpotent h w l,LinearMap.zero_apply] at eq
  have prev : y ∈ previous D := (Submodule.Quotient.mk_eq_zero _).mp eq.symm
  have read : (y (n+1) : B) = path D i w := by
    have r := hy 0
    rw [Nat.zero_add,e] at r
    exact r
  rw [←read]
  exact prev.2 n

theorem stable_arrow (a : Edge) {x : B} (hx : x ∈ layer D 11) :
    D.X a * x ∈ layer D 11 := by
  apply extend D _ hx
  intro i w hw
  rw [←path_cons]
  by_cases h : (a::w).length ≤ 11
  · exact path_mem D i h
  · exact shorten D i (by rw [List.length_cons] at h ⊢;omega) (by omega)

#print axioms shorten
#print axioms stable_arrow
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length

