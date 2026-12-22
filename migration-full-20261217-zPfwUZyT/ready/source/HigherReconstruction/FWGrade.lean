import HigherReconstruction.FWLength

/-!
# An explicit representation on the product of the associated graded layers
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length
open Edge Vanish
universe u
variable {R B : Type u} [CommRing R] [Ring B] [Algebra R B] {b : Weyl.Vec R} (D : Diagram b B)


/-- Products suffice: only finitely many positions enter each comparison. -/
abbrev Seq := ∀ n : ℕ, layer D n

def previous : Submodule R (Seq D) where
  carrier := {f | f 0 = 0 ∧ ∀ n, ((f (n+1)) : B) ∈ layer D n}
  zero_mem' := ⟨rfl,fun _ => Submodule.zero_mem _⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨(show x 0 + y 0 = 0 by rw [hx.1,hy.1,add_zero]),
      fun n => (layer D n).add_mem (hx.2 n) (hy.2 n)⟩
  smul_mem' := by
    intro r x hx
    exact ⟨(show r • x 0 = 0 by rw [hx.1,smul_zero]),
      fun n => (layer D n).smul_mem r (hx.2 n)⟩

abbrev Gr := Seq D ⧸ previous D

def stay (i : V) : Module.End R (Seq D) where
  toFun f n := ⟨D.E i * (f n : B),fix D i (f n).property⟩
  map_add' _ _ := by funext n;apply Subtype.ext;exact mul_add _ _ _
  map_smul' _ _ := by funext n;apply Subtype.ext;exact mul_smul_comm _ _ _

def rise (a : Edge) : Module.End R (Seq D) where
  toFun f
    | 0 => 0
    | n+1 => ⟨D.X a * (f n : B),move D a (f n).property⟩
  map_add' := by
    intro x y
    funext n
    cases n with
    | zero => exact (zero_add _).symm
    | succ n => apply Subtype.ext;exact mul_add _ _ _
  map_smul' := by
    intro r x
    funext n
    cases n with
    | zero => exact (smul_zero r : r • (0 : layer D 0) = 0).symm
    | succ n => apply Subtype.ext;exact mul_smul_comm _ _ _

theorem previous_stay (i : V) :
    previous D ≤ (previous D).comap (stay D i) := by
  intro x hx
  refine ⟨?_,fun n => fix D i (hx.2 n)⟩
  apply Subtype.ext
  change D.E i * (x 0 : B) = 0
  rw [hx.1];exact mul_zero _

theorem previous_rise (a : Edge) :
    previous D ≤ (previous D).comap (rise D a) := by
  intro x hx
  refine ⟨rfl,?_⟩
  intro n
  cases n with
  | zero =>
    change D.X a * (x 0 : B) ∈ layer D 0
    rw [hx.1];simpa only [Submodule.coe_zero,mul_zero] using (layer D 0).zero_mem
  | succ n => exact move D a (hx.2 n)

def vertex (i : V) : Module.End R (Gr D) :=
  (previous D).mapQ _ (stay D i) (previous_stay D i)

def arrow (a : Edge) : Module.End R (Gr D) :=
  (previous D).mapQ _ (rise D a) (previous_rise D a)

abbrev cls := (previous D).mkQ

theorem vertex_cls (i : V) (x : Seq D) : vertex D i (cls D x) = cls D (stay D i x) := rfl

theorem arrow_cls (a : Edge) (x : Seq D) : arrow D a (cls D x) = cls D (rise D a x) := rfl

#print axioms vertex_cls
#print axioms arrow_cls
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length

