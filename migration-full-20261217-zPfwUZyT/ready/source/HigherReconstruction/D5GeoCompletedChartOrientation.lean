import HigherReconstruction.GKDelete
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.Ring

/-!
# Which algebra is the original marked Čech algebra?

Karmazyn, arXiv:1709.02720v1 (8 September 2017), §2.2; Theorem 3.3,
p.11; §4.3, Proposition 4.15 (CBH), p.18. The latter presentation
and freeness concern the basic opposite endomorphism algebra. On the
original endomorphisms the traversal presentation uses reversed arrows
and unchanged vertex marks. This is not the spinor involution.

The external inputs below are the marked presentation after choosing
Cartan coordinates, and freeness over its Cartan ring. No identification
of an abstract isomorphism with a prescribed marking is inferred.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending
open Edge MulOpposite BalancedModel Vanish
universe u
variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {b : Weyl.Vec R}

/-- Dual Coxeter labels in the order extending, 1, 2, 3, +, −. -/
theorem affine_parameter (v : Weyl.Vec R) :
    -(v 0 + v 1) + (v 0 - v 1) + 2 * (v 1 - v 2) + 2 * (v 2 - v 3) +
      (v 3 - v 4) + (v 3 + v 4) = 0 := by ring

namespace Extended

/-- An anti-map reverses the arrows twice in each length-two moment.
In particular the signs on the extending summand do not change. -/
def reorient (D : Extended b A) (f : A ≃ₗ[R] B)
    (anti : ∀ x y, f x * f y = f (y * x)) (unit : f 1 = 1) : Extended b B where
  E i := f (D.E i)
  X a := f (D.X (rev a))
  U := f D.Z
  Z := f D.U
  ortho i j := by
    rw [anti,D.ortho]
    by_cases h : i = j
    · subst j; simp
    · simp [h,Ne.symm h]
  source a := by
    rw [anti]
    exact congrArg f (by simpa only [rev_rev] using D.target (rev a))
  target a := by rw [anti,D.source]
  sourceU := by rw [anti,D.targetZ]
  targetU := by rw [anti,D.sourceZ]
  sourceZ := by rw [anti,D.targetU]
  targetZ := by rw [anti,D.sourceU]
  extra := by rw [anti,← map_smul]; exact congrArg f D.extra
  first := by rw [anti,← map_smul]; exact congrArg f D.first
  second := by
    rw [anti,anti,anti,← map_sub,← map_sub,← map_smul]
    exact congrArg f D.second
  fork := by
    rw [anti,anti,anti,← map_add,← map_sub,← map_smul]
    exact congrArg f D.fork
  pos := by rw [anti,← map_smul]; exact congrArg f D.pos
  neg := by rw [anti,← map_smul]; exact congrArg f D.neg
  one := by rw [← map_add,← map_add,← map_add,← map_add,← map_add,D.one,unit]

def reversed (D : Extended b A) : Extended b Aᵐᵒᵖ :=
  D.reorient (opLinearEquiv R) (fun _ _ => rfl) rfl

def composition (D : Extended b Aᵐᵒᵖ) : Extended b A :=
  D.reorient (opLinearEquiv R).symm (fun _ _ => rfl) rfl

inductive Letter
  | point (i : Option V)
  | arrow (a : Edge)
  | out
  | back

def reflectLetter : Letter → Letter
  | .point i => .point i
  | .arrow a => .arrow (rev a)
  | .out => .back
  | .back => .out

def readLetter (D : Extended b A) : Letter → A
  | .point i => D.E i
  | .arrow a => D.X a
  | .out => D.U
  | .back => D.Z

def word (D : Extended b A) (w : List Letter) : A := (w.map D.readLetter).prod

/-- Length zero, endpoints, noncomposable words and both extending
arrows are included. Nothing is reduced modulo the extending vertex. -/
theorem composition_word (D : Extended b Aᵐᵒᵖ) (w : List Letter) :
    D.composition.word w = unop (D.word (w.map reflectLetter).reverse) := by
  rw [word,word,List.map_reverse,unop_list_prod,List.map_reverse,List.reverse_reverse,
    List.map_map,List.map_map]
  refine congrArg (fun f : Letter → A => (w.map f).prod) ?_
  funext a
  cases a <;> rfl

theorem composition_marks (D : Extended b Aᵐᵒᵖ) :
    (∀ i, D.composition.E i = unop (D.E i)) ∧
    (∀ a, D.composition.X a = unop (D.X (rev a))) ∧
    D.composition.U = unop D.Z ∧ D.composition.Z = unop D.U ∧
    D.composition.U * D.composition.Z = unop (D.U * D.Z) ∧
    D.composition.Z * D.composition.U = unop (D.Z * D.U) :=
  ⟨fun _ => rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩

end Extended

/-- Initiality for all representations of the full affine diagram,
including the extending vertex and both arrows incident to it. -/
theorem Universal.composition {D : Extended b Aᵐᵒᵖ} (h : Universal D) :
    Universal D.composition := by
  intro T r a H
  obtain ⟨f,⟨hv,hx,hu,hz⟩,uniq⟩ := h H.reversed
  refine ⟨f.unop,⟨fun i => congrArg unop (hv i),?_,congrArg unop hz,congrArg unop hu⟩,?_⟩
  · intro x
    have e := congrArg unop (hx (rev x))
    change unop (f (D.X (rev x))) = H.X (rev (rev x)) at e
    rw [rev_rev] at e
    exact e
  · rintro g ⟨ge,gx,gu,gz⟩
    apply AlgHom.op.injective
    refine Eq.trans (uniq g.op ⟨fun i => congrArg op (ge i),?_,congrArg op gz,
      congrArg op gu⟩) (AlgHom.op.apply_symm_apply f).symm
    intro x
    have e := gx (rev x)
    change g (unop (D.X (rev (rev x)))) = H.X (rev x) at e
    rw [rev_rev] at e
    exact congrArg op e

/-- Proposition 4.15, p.18, arXiv:1709.02720v1 (2017-09-08), as
an input on the opposite algebra. Output on the same endomorphisms
in the multiplication convention used by the Čech augmentation. -/
theorem on_endomorphisms {D : Extended b Aᵐᵒᵖ}
    (h : Universal D) (free : Module.Free R Aᵐᵒᵖ) :
    Universal D.composition ∧ Module.Free R A ∧ Module.Flat R A := by
  letI : Module.Free R A := Module.Free.of_equiv' free (opLinearEquiv R).symm
  exact ⟨h.composition,inferInstance,inferInstance⟩

theorem delete_on_endomorphisms {D : Extended b Aᵐᵒᵖ} {q : A →ₐ[R] B}
    (h : Universal D) (cut : QuotientBy q (unop (D.E none))) :
    Presented (erase (H:=D.composition) cut) :=
  deleted (H:=D.composition) cut h.composition

#print axioms affine_parameter
#print axioms Extended.reorient
#print axioms Extended.composition_word
#print axioms Extended.composition_marks
#print axioms Universal.composition
#print axioms on_endomorphisms
#print axioms delete_on_endomorphisms

end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending
