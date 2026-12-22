import HigherReconstruction.D5GeoMomentCorners

/-!
# Polynomial calculations valid in every representation of the moment quotient

The particular diagram inside the completed quotient is constructed below.
No normal form or faithful module for this algebra is required.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
open Edge

structure Diagram (b : Weyl.Vec R) (S : Type*) [Ring S] [Algebra R S] where
  E : V → S
  X : Edge → S
  ortho : ∀ i j, E i * E j = if i = j then E i else 0
  source : ∀ a, E (src a) * X a = X a
  target : ∀ a, X a * E (src (rev a)) = X a
  first : X u₁ * X v₁ = (b 0-b 1) • E 0
  second : X u₂ * X v₂ - X v₁ * X u₁ = (b 1-b 2) • E 1
  fork : X Edge.plus * X qplus + X Edge.minus * X qminus -
    X v₂ * X u₂ = (b 2-b 3) • E 2
  pos : X qplus * X Edge.plus = -(b 3-b 4) • E 3
  neg : X qminus * X Edge.minus = -(b 3+b 4) • E 4

def diagram (I : Ideal R) (b : Weyl.Vec R) : Diagram b (A I b) where
  E := vtx I b
  X := arr I b
  ortho := vtx_mul I b
  source a := by erw [vtx_arr,if_pos rfl]
  target a := by erw [arr_vtx,if_pos rfl]
  first := first I b
  second := second I b
  fork := fork I b
  pos := shortPlus I b
  neg := shortMinus I b

namespace Diagram
variable {b : Weyl.Vec R} (D : Diagram b S)

theorem idem (i : V) : D.E i * D.E i = D.E i := by erw [D.ortho,if_pos rfl]

def w₁ := b 0 • D.E 0
def w₂ := D.X v₁ * D.X u₁ + b 1 • D.E 1
def w := D.X v₂ * D.X u₂ + b 2 • D.E 2
def p := D.X u₁ * D.X u₂
def q := D.X v₂ * D.X v₁

theorem left_p : D.E 0 * D.p = D.p := by erw [p,← mul_assoc,D.source u₁]
theorem right_p : D.p * D.E 2 = D.p := by erw [p,mul_assoc,D.target u₂]
theorem left_q : D.E 2 * D.q = D.q := by erw [q,← mul_assoc,D.source v₂]
theorem right_q : D.q * D.E 0 = D.q := by erw [q,mul_assoc,D.target v₁]

theorem left_w : D.E 2 * D.w = D.w := by
  erw [w,mul_add,← mul_assoc,D.source v₂,mul_smul_comm,D.idem]

theorem right_w : D.w * D.E 2 = D.w := by
  erw [w,add_mul,mul_assoc,D.target u₂,smul_mul_assoc,D.idem]

end Diagram

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
