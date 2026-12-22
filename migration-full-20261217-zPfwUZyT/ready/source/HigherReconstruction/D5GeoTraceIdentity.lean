import HigherReconstruction.D5GeoCyclicAnti

/-!
# Integral cocentre identity, no division by a coordinate

qDiv uses the fact that b₂ = −b₁. The formal proof is a polynomial
identity, valid over rings with torsion as long as 2 is a unit.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

open Edge
namespace Diagram
variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
  {b : Weyl.Vec R} (D : Diagram b S)

variable {T : Type*} [AddCommGroup T] [Module R T]
  (τ : S →ₗ[R] T) (cyc : ∀ x y, τ (x*y) = τ (y*x))

def qvec (b : Weyl.Vec R) : Weyl.Vec R :=
  ![b 1*b 2*b 3*b 4,b 0*b 2*b 3*b 4,b 0*b 1*b 3*b 4,
    b 0*b 1*b 2*b 4,b 0*b 1*b 2*b 3]

def qDiv (b : Weyl.Vec R) : Weyl.Vec R :=
  ![-(b 2*b 3*b 4),b 2*b 3*b 4,-(b 0*b 3*b 4),-(b 0*b 2*b 4),-(b 0*b 2*b 3)]

theorem product_q (b : Weyl.Vec R) (i : V) :
    b i * qvec b i = Weyl.orbitProduct b := by
  fin_cases i <;> simp [Weyl.orbitProduct,Fin.prod_univ_succ,qvec] <;> ring

theorem integral_q (opp : b 1 = -b 0) (i : V) :
    b 0 * qDiv b i = qvec b i := by
  fin_cases i <;> simp [qvec,qDiv,opp] <;> ring

variable (h : R) (hh : h+h=1) (opp : b 1 = -b 0)
include cyc hh opp

set_option maxHeartbeats 860000 in
theorem expansion :
    (2:R) • τ (D.z h) =
      -D.eval τ (Weyl.momentE (fun i => b i^3)) +
      (b 0*b 2+δ b) • D.eval τ (Weyl.momentE b) +
      D.eval τ (Weyl.momentE (qDiv b)) := by
  rw [D.twice_z τ cyc h hh opp,D.trace_cube τ cyc h hh,D.trace_w τ cyc h hh,
    D.backtrace τ cyc 2 (by decide),D.B3 τ,show τ (D.E 0) = D.B τ 0 from rfl,
    D.eval_basis,D.eval_basis,D.eval_basis]
  simp [qDiv,γ,δ,opp]
  module

theorem trace_z :
    τ (D.z h) = h • D.eval τ (Weyl.momentE (qDiv b)) := by
  have hz := D.expansion τ cyc h hh opp
  rw [D.cubic_zero τ cyc h hh,D.linear_zero τ cyc h hh,neg_zero,smul_zero,add_zero,zero_add] at hz
  rw [← hz,smul_smul,mul_two,hh,one_smul]


end Diagram

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
