import HigherReconstruction.FRPresent
import Mathlib.Algebra.FreeAlgebra

/-!
# An explicit ordinary path presentation by generators and relations
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Polynomial
open Edge
universe u
variable {R : Type u} [CommRing R] {b : Weyl.Vec R}


abbrev Raw (R : Type u) [CommRing R] := FreeAlgebra R (V ⊕ Edge)
def E (i : V) : Raw R := FreeAlgebra.ι R (.inl i)
def X (a : Edge) : Raw R := FreeAlgebra.ι R (.inr a)

/-- Equalities imposed in the unital associative free algebra. -/
inductive Rule (b : Weyl.Vec R) : Raw R → Raw R → Prop where
  | one : Rule b (E 0 + E 1 + E 2 + E 3 + E 4) 1
  | ortho (i j : V) : Rule b (E i * E j) (if i = j then E i else 0)
  | source (a : Edge) : Rule b (E (src a) * X a) (X a)
  | target (a : Edge) : Rule b (X a * E (src (rev a))) (X a)
  | first : Rule b (X u₁ * X v₁) ((b 0-b 1) • E 0)
  | second : Rule b (X u₂ * X v₂ - X v₁ * X u₁) ((b 1-b 2) • E 1)
  | fork : Rule b (X Edge.plus * X qplus + X Edge.minus * X qminus - X v₂ * X u₂)
      ((b 2-b 3) • E 2)
  | pos : Rule b (X qplus * X Edge.plus) (-(b 3-b 4) • E 3)
  | neg : Rule b (X qminus * X Edge.minus) (-(b 3+b 4) • E 4)

def relations (b : Weyl.Vec R) : Ideal (Raw R) :=
  (TwoSidedIdeal.span {z | ∃ x y, Rule b x y ∧ x-y=z}).asIdeal

instance (b : Weyl.Vec R) : (relations b).IsTwoSided := by unfold relations; infer_instance

abbrev RingAt (b : Weyl.Vec R) := Raw R ⧸ relations b
def q (b : Weyl.Vec R) : Raw R →ₐ[R] RingAt b := Ideal.Quotient.mkₐ R _

theorem holds {x y : Raw R} (r : Rule b x y) : q b x = q b y := by
  rw [←sub_eq_zero,←map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (show x-y ∈ relations b from TwoSidedIdeal.subset_span ⟨x,y,r,rfl⟩)

def generators (b : Weyl.Vec R) : Diagram b (RingAt b) where
  E i := q b (E i)
  X a := q b (X a)
  ortho i j := by rw [←map_mul,holds (Rule.ortho i j),apply_ite (q b),map_zero]
  source a := by rw [←map_mul,holds (Rule.source a)]
  target a := by rw [←map_mul,holds (Rule.target a)]
  first := by rw [←map_mul,holds Rule.first,map_smul]
  second := by rw [←map_mul,←map_mul,←map_sub,holds Rule.second,map_smul]
  fork := by rw [←map_mul,←map_mul,←map_mul,←map_add,←map_sub,holds Rule.fork,map_smul]
  pos := by rw [←map_mul,holds Rule.pos,map_smul]
  neg := by rw [←map_mul,holds Rule.neg,map_smul]

theorem full (b : Weyl.Vec R) : Full (generators b) := by
  have e := holds (b:=b) Rule.one
  simp only [map_add,map_one] at e
  exact e

#print axioms generators
#print axioms full
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Polynomial

