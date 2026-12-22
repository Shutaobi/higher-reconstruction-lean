import HigherReconstruction.D5GeoMOVRootData
import HigherReconstruction.D5GeoArc

/-! Opposites preserve the actual deformed moment parameters when the
arrow directions are reversed; swapping spinor *marks* instead reverses
the last Cartan coordinate. These are distinct operations. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment
open Edge MulOpposite
universe u
variable {R S : Type u} [CommRing R] [Ring S] [Algebra R S]
variable {b : Weyl.Vec R}

namespace Diagram
def opposite (D : Diagram b S) : Diagram b Sᵐᵒᵖ where
  E i := op (D.E i)
  X a := op (D.X (rev a))
  ortho i j := by
    apply unop_injective
    change D.E j * D.E i = unop (if i = j then op (D.E i) else 0)
    by_cases h : i = j
    · subst j; simp [D.idem]
    · simp [h,Ne.symm h,D.ortho]
  source a := by
    apply unop_injective
    change D.X (rev a) * D.E (src a) = D.X (rev a)
    simpa only [rev_rev] using D.target (rev a)
  target a := by
    apply unop_injective
    exact D.source (rev a)
  first := by apply unop_injective; exact D.first
  second := by apply unop_injective; exact D.second
  fork := by apply unop_injective; exact D.fork
  pos := by apply unop_injective; exact D.pos
  neg := by apply unop_injective; exact D.neg

def flipCartan (b : Weyl.Vec R) : Weyl.Vec R := ![b 0,b 1,b 2,b 3,-b 4]

def spinArrow : Edge → Edge
  | .plus => .minus
  | .minus => .plus
  | .qplus => .qminus
  | .qminus => .qplus
  | a => a

local notation "σ" => Equiv.swap (3 : V) 4

theorem spin_src (a : Edge) : src (spinArrow a) = σ (src a) := by
  cases a <;> decide

theorem spin_rev (a : Edge) : rev (spinArrow a) = spinArrow (rev a) := by
  cases a <;> rfl

def spin (D : Diagram b S) : Diagram (flipCartan b) S where
  E i := D.E (σ i)
  X a := D.X (spinArrow a)
  ortho i j := by rw [D.ortho]; simp
  source a := by rw [← spin_src]; exact D.source _
  target a := by rw [← spin_src,← spin_rev]; exact D.target _
  first := by simpa [flipCartan,spinArrow] using D.first
  second := by simpa [flipCartan,spinArrow] using D.second
  fork := by
    change D.X Edge.minus * D.X qminus + D.X Edge.plus * D.X qplus -
      D.X v₂ * D.X u₂ = (b 2-b 3) • D.E 2
    rw [add_comm (D.X Edge.minus * D.X qminus)]
    exact D.fork
  pos := by
    change D.X qminus * D.X Edge.minus = -(b 3-(-b 4)) • D.E 4
    simpa using D.neg
  neg := by
    change D.X qplus * D.X Edge.plus = -(b 3+(-b 4)) • D.E 3
    simpa [sub_eq_add_neg] using D.pos

theorem marked_opposite_spin (D : Diagram b S) (i : V) :
    D.opposite.spin.E i = op (D.E (MOV.reflect i)) := by
  rw [MOV.reflect_marked]
  rfl

theorem flip_not_chosen_arc {K : Type u} [Field K] [CharZero K] (c d : K) :
    flipCartan (Weyl.diskArc c) ≠ Weyl.diskArc d := by
  intro h
  have z := congrArg (fun v => PowerSeries.coeff 2 (v (4 : V))) h
  change PowerSeries.coeff 2 (-Weyl.diskArc c 4) =
    PowerSeries.coeff 2 (Weyl.diskArc d 4) at z
  rw [map_neg, Weyl.leading, Weyl.leading] at z
  have q : -(4 : K) = 4 := by simpa [Weyl.α] using z
  norm_num at q

#print axioms flip_not_chosen_arc
#print axioms opposite
#print axioms spin
#print axioms marked_opposite_spin
end Diagram
end HigherReconstruction.D5Contact.Formal.Geometry.Moment
