import HigherReconstruction.PeifferBridge
import HigherReconstruction.FRPresent

/-!
# The ordinary affine D₅ diagram in the same traversal convention
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u
variable {R : Type u} [CommRing R] {S : Type u} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}
  {B : Type u} [Ring B] [Algebra R B] {D : Diagram b B}



open BalancedModel
namespace Extending


/-- The extra end none is the extending vertex, adjacent to vertex 2
(index 1). Forward U runs from none to 2. The negative highest root
gives the coefficient −(b₁ + b₂). The X arrows have exactly the earlier
finite orientation. This definition is purely by relations. -/
structure Extended (b : Weyl.Vec R) (B : Type u) [Ring B] [Algebra R B] where
  E : Option V → B
  X : Edge → B
  U : B
  Z : B
  ortho : ∀ i j, E i * E j = if i = j then E i else 0
  source : ∀ a, E (some (src a)) * X a = X a
  target : ∀ a, X a * E (some (src (rev a))) = X a
  sourceU : E none * U = U
  targetU : U * E (some 1) = U
  sourceZ : E (some 1) * Z = Z
  targetZ : Z * E none = Z
  extra : U * Z = -(b 0 + b 1) • E none
  first : X u₁ * X v₁ = (b 0 - b 1) • E (some 0)
  second : X u₂ * X v₂ - X v₁ * X u₁ - Z * U = (b 1 - b 2) • E (some 1)
  fork : X Edge.plus * X qplus + X Edge.minus * X qminus -
    X v₂ * X u₂ = (b 2 - b 3) • E (some 2)
  pos : X qplus * X Edge.plus = -(b 3 - b 4) • E (some 3)
  neg : X qminus * X Edge.minus = -(b 3 + b 4) • E (some 4)
  one : E none + (E (some 0) + E (some 1) + E (some 2) + E (some 3) + E (some 4)) = 1

/-- The input from a universal presentation is a genuine initiality
property for arbitrary representations of the full doubled diagram. -/
def Universal (D : Extended b B) : Prop :=
  ∀ {T : Type u} [Ring T] [Algebra R T] (H : Extended b T),
  ∃! f : B →ₐ[R] T,
    (∀ i, f (D.E i) = H.E i) ∧ (∀ a, f (D.X a) = H.X a) ∧ f D.U = H.U ∧ f D.Z = H.Z

/-- Every ordinary finite representation extends by zero at the
extending vertex, and on both new arrows. -/
def pad (D : Diagram b B) (h : Full D) : Extended b B where
  E := fun i => i.elim 0 D.E
  X := D.X
  U := 0
  Z := 0
  ortho := by
    rintro (_|i) (_|j)
    · simp
    · simp
    · simp
    · simpa using D.ortho i j
  source := D.source
  target := D.target
  sourceU := mul_zero _
  targetU := zero_mul _
  sourceZ := mul_zero _
  targetZ := zero_mul _
  extra := by simp
  first := D.first
  second := by rw [zero_mul,sub_zero];exact D.second
  fork := D.fork
  pos := D.pos
  neg := D.neg
  one := by simpa [Full] using h

#print axioms pad
#print axioms Universal

end Extending

end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

