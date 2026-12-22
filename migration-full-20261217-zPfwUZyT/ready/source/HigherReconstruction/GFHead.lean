import HigherReconstruction.FWFinite

/-!
# Characters of the ordinary preprojective algebra are exactly the vertex characters
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Relabel
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]
set_option maxHeartbeats 1800000
open Vanish Length
variable {D : Diagram (0 : Weyl.Vec K) B} (p : Presented D)



def simple (K : Type u) [Field K] (i : V) : Diagram (0 : Weyl.Vec K) K where
  E j := if i = j then 1 else 0
  X _ := 0
  ortho j k := by
    by_cases h : i = j
    · subst j;simp
    · simp [h]
  source _ := mul_zero _
  target _ := zero_mul _
  first := by simp
  second := by simp
  fork := by simp
  pos := by simp
  neg := by simp

theorem full (K : Type u) [Field K] (i : V) : Full (simple K i) := by
  fin_cases i <;> simp [Full,simple]

def χ (i : V) := p.lift (simple K i) (full K i)

theorem χ_e (i j : V) : χ p i (D.E j) = if i = j then 1 else 0 :=
  p.lift_e _ _ _

theorem χ_a (i : V) (a : Edge) : χ p i (D.X a) = 0 :=
  p.lift_a _ _ _

theorem distinct : Function.Injective (χ p) := by
  intro i j h
  have e := DFunLike.congr_fun h (D.E j)
  rw [χ_e,χ_e,if_pos rfl] at e
  by_contra k
  rw [if_neg k] at e
  exact zero_ne_one e

theorem no_arrow (f : B →ₐ[K] K) (a : Edge) : f (D.X a) = 0 := by
  have z : src (rev a) ≠ src a := by cases a <;> decide
  have e : D.X a * D.X a = 0 := by
    calc
      _ = D.X a * D.E (src (rev a)) * D.X a := by rw [D.target]
      _ = 0 := by rw [mul_assoc,vertex_edge,if_neg z,mul_zero]
  have h := congrArg f e
  rw [map_mul,map_zero] at h
  exact (mul_eq_zero.mp h).elim id id

theorem all_characters (f : B →ₐ[K] K) : ∃ i : V, f = χ p i := by
  have hex : ∃ i : V, f (D.E i) ≠ 0 := by
    by_contra! h
    have h1 := congrArg f (show D.E 0 + D.E 1 + D.E 2 + D.E 3 + D.E 4 = 1 from p.one)
    simp only [map_add,map_one,h,zero_add] at h1
    exact zero_ne_one h1
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,p.ext _ _ ?_ (fun a => (no_arrow f a).trans (χ_a p i a).symm)⟩
  intro j
  rw [χ_e]
  apply mul_left_cancel₀ hi
  rw [←map_mul,D.ortho]
  split <;> simp

#print axioms distinct
#print axioms all_characters
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Relabel

