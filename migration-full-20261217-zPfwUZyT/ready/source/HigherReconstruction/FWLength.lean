import HigherReconstruction.FRPresent

/-!
# The actual length filtration in an arbitrary deformed diagram
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length
open Edge Vanish
universe u
variable {R B : Type u} [CommRing R] [Ring B] [Algebra R B] {b : Weyl.Vec R} (D : Diagram b B)


def words (n : ℕ) : Set (List Edge) := {w | w.length ≤ n}

theorem finite_words (n : ℕ) : (words n).Finite := by
  induction n with
  | zero =>
    have e : words 0 = {[]} := by ext; simp [words]
    rw [e]; exact Set.finite_singleton _
  | succ n ih =>
    apply ((Set.finite_iUnion fun a : Edge => ih.image (List.cons a)).insert []).subset
    intro w hw
    cases w with
    | nil => exact Set.mem_insert _ _
    | cons a w =>
      rw [Set.mem_insert_iff]
      exact Or.inr (Set.mem_iUnion.mpr ⟨a,w,Nat.le_of_succ_le_succ hw,rfl⟩)

def path (i : V) (w : List Edge) := (w.map D.X).prod * D.E i

theorem path_nil (i : V) : path D i [] = D.E i := one_mul _

theorem path_cons (i : V) (a : Edge) (w : List Edge) :
    path D i (a::w) = D.X a * path D i w := mul_assoc _ _ _

def layer (n : ℕ) : Submodule R B :=
  Submodule.span R (⋃ i : V, path D i '' words n)

theorem finite_layer (n : ℕ) : (layer D n).FG :=
  Submodule.fg_span (Set.finite_iUnion fun i => (finite_words n).image (path D i))

theorem path_mem {n : ℕ} (i : V) {w : List Edge} (hw : w.length ≤ n) :
    path D i w ∈ layer D n :=
  Submodule.subset_span (Set.mem_iUnion.mpr ⟨i,w,hw,rfl⟩)

theorem vertex_mem (n : ℕ) (i : V) : D.E i ∈ layer D n :=
  path_nil D i ▸ path_mem D i (w:=[]) (Nat.zero_le n)

theorem mono {m n : ℕ} (h : m ≤ n) : layer D m ≤ layer D n := by
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨i,w,hw,rfl⟩ := Set.mem_iUnion.mp hx
  exact path_mem D i (le_trans hw h)

theorem extend {n : ℕ} {T : Submodule R B} {a : B}
    (h : ∀ i (w : List Edge), w.length ≤ n → a * path D i w ∈ T)
    {x : B} (hx : x ∈ layer D n) : a*x ∈ T := by
  refine Submodule.span_induction (p:=fun y _ => a*y ∈ T) ?_ ?_ ?_ ?_ hx
  · intro x hx
    obtain ⟨i,w,hw,rfl⟩ := Set.mem_iUnion.mp hx
    exact h i w hw
  · change a*0 ∈ T;rw [mul_zero];exact T.zero_mem
  · intro x y _ _ hx hy;rw [mul_add];exact T.add_mem hx hy
  · intro r y _ hy;rw [mul_smul_comm];exact T.smul_mem _ hy

theorem move {n : ℕ} (a : Edge) {x : B} (hx : x ∈ layer D n) :
    D.X a*x ∈ layer D (n+1) := by
  apply extend D _ hx
  intro i w hw
  rw [←path_cons]
  exact path_mem D i (Nat.succ_le_succ hw)

theorem fix {n : ℕ} (v : V) {x : B} (hx : x ∈ layer D n) : D.E v*x ∈ layer D n := by
  apply extend D _ hx
  intro i w hw
  cases w with
  | nil =>
    rw [path_nil,D.ortho]
    split
    · exact vertex_mem D _ _
    · exact Submodule.zero_mem _
  | cons a w =>
    rw [path_cons,←mul_assoc,vertex_edge]
    split
    · rw [←path_cons];exact path_mem D i hw
    · rw [zero_mul];exact Submodule.zero_mem _

#print axioms finite_layer
#print axioms move
#print axioms fix
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length

