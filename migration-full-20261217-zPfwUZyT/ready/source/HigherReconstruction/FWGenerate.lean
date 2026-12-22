import HigherReconstruction.FRPresent

/-!
# Generation by vertices and arrows is a consequence of the ordinary universal property
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length
open Edge Vanish
universe u
variable {R B : Type u} [CommRing R] [Ring B] [Algebra R B] {b : Weyl.Vec R} (D : Diagram b B)


variable (T : Subalgebra R B) (he : ∀ i, D.E i ∈ T) (ha : ∀ a, D.X a ∈ T)

def inside : Diagram b T where
  E i := ⟨D.E i,he i⟩
  X a := ⟨D.X a,ha a⟩
  ortho i j := by
    apply Subtype.ext
    split
    · next h => exact (D.ortho i j).trans (if_pos h)
    · next h => exact (D.ortho i j).trans (if_neg h)
  source a := Subtype.ext (D.source a)
  target a := Subtype.ext (D.target a)
  first := Subtype.ext D.first
  second := Subtype.ext D.second
  fork := Subtype.ext D.fork
  pos := Subtype.ext D.pos
  neg := Subtype.ext D.neg

include he ha in
theorem generate (p : Presented D) (x : B) : x ∈ T := by
  have h : Full (inside D T he ha) := Subtype.ext p.one
  let f := p.lift (inside D T he ha) h
  have e : T.val.comp f = AlgHom.id R B := by
    apply p.ext
    · intro i;exact congrArg T.val (p.lift_e _ h i)
    · intro a;exact congrArg T.val (p.lift_a _ h a)
  have k : T.val (f x) = x := DFunLike.congr_fun e x
  exact k ▸ (show T.val (f x) ∈ T from (f x).property)

def preserves (U : Submodule R B) : Subalgebra R B where
  carrier := {x | ∀ y ∈ U, x*y ∈ U}
  zero_mem' := by intro y _;rw [zero_mul];exact U.zero_mem
  one_mem' := by intro y hy;rw [one_mul];exact hy
  add_mem' := by intro x y hx hy z hz;rw [add_mul];exact U.add_mem (hx z hz) (hy z hz)
  mul_mem' := by intro x y hx hy z hz;rw [mul_assoc];exact hx _ (hy z hz)
  algebraMap_mem' r := by
    intro x hx
    rw [←Algebra.smul_def];exact U.smul_mem _ hx

theorem exhaustive (p : Presented D) (U : Submodule R B) (one : (1:B) ∈ U)
    (e : ∀ i y, y ∈ U → D.E i*y ∈ U) (a : ∀ j y, y ∈ U → D.X j*y ∈ U) : U = ⊤ := by
  apply top_unique
  intro x _
  have h := generate D (preserves U) e a p x
  simpa only [mul_one] using h 1 one

#print axioms exhaustive
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length

