import HigherReconstruction.D5GeoSquareShift
import HigherReconstruction.D5GeoDirection

/-!
# Evaluating the parameter in the literal centre of a diagram

A first-order variation supported in e₁ contributes only its first
simple-root coordinate. This is a calculation in S before projection
to the topological cocentre.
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

local notation "Z" => Subalgebra.center R S

def diagZ (a : Weyl.Vec Z) : S :=
  (a 0 : S) * D.E 0 + (a 1 : S) * D.E 1 + (a 2 : S) * D.E 2 +
  (a 3 : S) * D.E 3 + (a 4 : S) * D.E 4

def Evalue (a : Weyl.Vec Z) : S := D.diagZ (Weyl.momentE a)

theorem diagZ_add (a d : Weyl.Vec Z) : D.diagZ (a+d) = D.diagZ a + D.diagZ d := by
  simp only [diagZ,Pi.add_apply,Subalgebra.coe_add,add_mul]
  abel

theorem Evalue_add (a d : Weyl.Vec Z) : D.Evalue (a+d) = D.Evalue a + D.Evalue d := by
  have e : Weyl.momentE (a+d) = Weyl.momentE a + Weyl.momentE d := by
    funext i
    fin_cases i <;> simp [Weyl.momentE] <;> abel
  rw [Evalue,e,diagZ_add];rfl

theorem diagZ_base (a : Weyl.Vec R) :
    D.diagZ (algebraMap R Z ∘ a) = a 0 • D.E 0 + a 1 • D.E 1 + a 2 • D.E 2 +
      a 3 • D.E 3 + a 4 • D.E 4 := by
  simp only [diagZ,Function.comp_apply,Subalgebra.coe_algebraMap,Algebra.smul_def]

theorem support {z : S} (hz : z * D.E 0 = z) (a : Z) (i : V) (hi : 0 ≠ i) :
    (z * (a:S)) * D.E i = 0 := by
  rw [(Subalgebra.mem_center_iff.mp a.property z),mul_assoc,← hz, mul_assoc z,
    D.ortho,if_neg hi,mul_zero,mul_zero]

theorem diagZ_corner (z : Z) (hz : (z:S)*D.E 0=z) (a : Weyl.Vec Z) :
    D.diagZ (fun i => z*a i) = (a 0:S) * (z:S) := by
  simp only [diagZ,Subalgebra.coe_mul]
  rw [D.support hz _ 1 (by decide),D.support hz _ 2 (by decide),D.support hz _ 3 (by decide),
    D.support hz _ 4 (by decide),add_zero,add_zero,add_zero,add_zero,
    Subalgebra.mem_center_iff.mp (a 0).property (z:S),mul_assoc,hz]

theorem Evalue_corner (z : Z) (hz : (z:S)*D.E 0=z) (a : Weyl.Vec Z) :
    D.Evalue (fun i => z*a i) = (↑(a 0-a 1) : S) * (z:S) := by
  have h : Weyl.momentE (fun i => z*a i) = fun i => z*Weyl.momentE a i := by
    funext i
    fin_cases i <;> simp [Weyl.momentE,mul_sub,mul_add]
  rw [Evalue,h,D.diagZ_corner z hz];rfl

variable {K : Type*} [Field K]

theorem eval_shift (η : K →+* Z) (t u : Z) (c : K)
    (hu : u^2=0) (ht : t^2*u=0) (hz : (u:S) * D.E 0 = u) :
    D.Evalue (Weyl.cartanArc η (t+u) c) =
      D.Evalue (Weyl.cartanArc η t c) + (2:S)*(2:S)*(t:S)*(u:S) := by
  let a : Weyl.Vec Z := fun i => η (Weyl.α i : K)
  have e : Weyl.cartanArc η (t+u) c =
      Weyl.cartanArc η t c + (fun i => (2*t*u)*a i) := funext (Shift.cartan η t u c hu ht)
  have he : ((↑(2*t*u)):S) * D.E 0 = ((↑(2*t*u)):S) := by
    simp only [Subalgebra.coe_mul,mul_assoc,hz]
  have ea : a 0 - a 1 = 2 := by simp [a,Weyl.α,one_add_one_eq_two]
  rw [e,D.Evalue_add,D.Evalue_corner _ he a,ea]
  simp only [Subalgebra.coe_mul,show ((↑(2:Z)):S) = 2 from rfl,mul_assoc]

end Diagram

variable {R : Type*} [CommRing R]

theorem value_base (I : Ideal R) (b a : Weyl.Vec R) :
    (diagram I b).Evalue (algebraMap R (Subalgebra.center R (A I b)) ∘ a) = diagA I b a := by
  rw [Diagram.Evalue,← Weyl.map_moment,Diagram.diagZ_base]
  simp only [diagA,diag,map_add,map_smul]; rfl


end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
