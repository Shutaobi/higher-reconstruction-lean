import HigherReconstruction.GADrop

/-!
# A₁ ⊔ A₃ with three quadratic relations and four nonzero slots
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]


/-- We retain the original vertex labels but omit the bivalent vertex.
The isolated node is 0. The three-vertex chain has central node 2 and
leaves 3, 4; each arrow has its reverse. -/
structure Arms (B : Type u) [Ring B] where
  E : V → B
  gone : E 1 = 0
  one : E 0 + E 2 + E 3 + E 4 = 1
  ortho : ∀ i j, E i * E j = if i = j then E i else 0
  U : B
  V' : B
  P : B
  Q' : B
  sU : E 2 * U = U
  tU : U * E 3 = U
  sV : E 3 * V' = V'
  tV : V' * E 2 = V'
  sP : E 2 * P = P
  tP : P * E 4 = P
  sQ : E 4 * Q' = Q'
  tQ : Q' * E 2 = Q'
  center : U * V' + P * Q' = 0
  left : V' * U = 0
  right : Q' * P = 0

namespace Arms

variable (L : Arms B)
def X : Edge → B
  | Edge.plus => L.U | qplus => L.V' | Edge.minus => L.P | qminus => L.Q'
  | _ => 0

def pad (K : Type u) [Field K] [Algebra K B] : Undeformed K B where
  E := L.E
  X := L.X
  ortho := L.ortho
  source a := by
    cases a <;> simp [src,X,L.sU,L.sV,L.sP,L.sQ]
  target a := by
    cases a <;> simp [rev,src,X,L.tU,L.tV,L.tP,L.tQ]
  first := by simp [X]
  second := by simp [X]
  fork := by simp [X,L.center]
  pos := by simp [X,L.left]
  neg := by simp [X,L.right]

theorem unital (K : Type u) [Field K] [Algebra K B] : Full (L.pad K) := by
  change L.E 0 + L.E 1 + L.E 2 + L.E 3 + L.E 4 = 1
  rw [L.gone,add_zero,L.one]

end Arms
variable {D : Undeformed K B}

theorem no_u₁ (z : D.E 1 = 0) : D.X u₁ = 0 := by
  have h := D.target u₁
  change D.X u₁ * D.E 1 = _ at h
  rw [z,mul_zero] at h;exact h.symm

theorem no_u₂ (z : D.E 1 = 0) : D.X u₂ = 0 := by
  have h := D.source u₂
  change D.E 1 * D.X u₂ = _ at h
  rw [z,zero_mul] at h;exact h.symm

theorem no_v₁ (z : D.E 1 = 0) : D.X v₁ = 0 := by
  have h := D.source v₁
  change D.E 1 * D.X v₁ = _ at h
  rw [z,zero_mul] at h;exact h.symm

theorem no_v₂ (z : D.E 1 = 0) : D.X v₂ = 0 := by
  have h := D.target v₂
  change D.X v₂ * D.E 1 = _ at h
  rw [z,mul_zero] at h;exact h.symm

def arms (h : Full D) (z : D.E 1 = 0) : Arms B where
  E := D.E
  gone := z
  one := by
    change D.E 0 + D.E 1 + D.E 2 + D.E 3 + D.E 4 = 1 at h
    rwa [z,add_zero] at h
  ortho := D.ortho
  U := D.X Edge.plus
  V' := D.X qplus
  P := D.X Edge.minus
  Q' := D.X qminus
  sU := D.source Edge.plus
  tU := D.target Edge.plus
  sV := D.source qplus
  tV := D.target qplus
  sP := D.source Edge.minus
  tP := D.target Edge.minus
  sQ := D.source qminus
  tQ := D.target qminus
  center := by simpa only [no_u₂ z,mul_zero,sub_zero,Pi.zero_apply,zero_smul] using D.fork
  left := by simpa using D.pos
  right := by simpa using D.neg

#print axioms Arms.pad
#print axioms arms
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted

