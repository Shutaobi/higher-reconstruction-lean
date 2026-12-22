import HigherReconstruction.OddRoofAnyGauge
/-! Derive the log witness from an actual strict comparison and the
triangular bound. The fixed side is deliberately not automatic: strict
unitality alone does not imply σ-equivariance of a comparison. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

variable {mode : Bool} {p c i a s n u e : ℤ} {f t : Arrays P}
variable {M : ℤ} {j l : Side} {a₀ b₀ : ℕ → Arrays P}
open Gauge
open Finset
variable [CharZero k] {X U : Arrays P}

namespace AnyOrbit
open HigherReconstruction.ContactFormal.BarLog

def Tangent (f : Arrays P) : Prop :=
  ∀ x y, f [x] y - Finsupp.single x (1:k) y ≠ 0 → order P x < order P y

omit [CharZero k] in
theorem tangent_triangular (t : Tangent P f) : Triangular (deviation f) (order P) := by
  apply taylor_triangular (order P) f (unary f)
  · exact fun x => (unary_single f x).symm
  · intro x y hxy
    rw [unary_single] at hxy
    exact t x y hxy

theorem construct (ordinary : j ≠ .fixed)
    (gf : Graded (wt j.parity P.g) (wt j.parity P.g) f)
    (st : HigherReconstruction.HHBarMap.Strict (P.u,0) (P.u,0) f)
    (t : Tangent P f) (large : 3*((Fintype.card I:ℤ)+1) < M) :
    ∃ X, LogWitness P j M f X := by
  have tr := tangent_triangular P t
  have nil := triangular_locally_nilpotent (deviation f) (order P) (Fintype.card I) (order_cap P) tr
  let X := Characteristic.read (logarithm (deviation f) nil)
  have g : ArrayGraded (wt j.parity P.g) 0 X := (log_form gf nil).read_grade
  have mem : X ∈ space P j 0 := by
    cases j with
    | even | odd => exact ⟨log_normal st nil,g⟩
    | fixed => exact (ordinary rfl).elim
  refine ⟨X,nil,log_closed gf nil,(tail_iff P).mpr ⟨mem,?_⟩⟩
  intro w z hz
  rw [weight,change_of_grade P (mode:=j.parity) g hz]
  match w with
  | [] =>
    change z ∈ (Characteristic.read (logarithm (deviation f) nil) []).support at hz
    rw [log_nil] at hz
    simp at hz
  | [x] =>
    have t := log_unary tr nil x z hz
    simp only [order] at t
    simp only [List.length_cons,List.length_nil,Nat.cast_succ,Nat.cast_zero,
      changeExt,degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,exterior]
    ring_nf
    omega
  | x::y::w =>
    have g := (exterior_interval P (x::y::w) z).1
    have hp : 0 < (M-2*(Fintype.card I:ℤ)-1)*(((x::y::w).length:ℤ)-1) :=
      mul_pos (by omega) (by simp)
    have hl : 0 ≤ (Fintype.card I:ℤ)*(((x::y::w).length:ℤ)-2) :=
      mul_nonneg (Nat.cast_nonneg _) (by simp;omega)
    linarith [show 2 ≤ ((x::y::w).length:ℤ) by simp;omega]


theorem from_map (ordinary : j ≠ .fixed)
    (gf : Graded (wt j.parity P.g) (wt j.parity P.g) f)
    (st : HigherReconstruction.HHBarMap.Strict (P.u,0) (P.u,0) f)
    (t : Tangent P f) (large : 3*((Fintype.card I:ℤ)+1) < M)
    {V : Arrays P} (hu : U [] = 0) (hv : V [] = 0)
    (h : Compares P j f U V) (m : MC P j M (U-(raw P j).m)) :
    Joined P j M (U-(raw P j).m) (V-(raw P j).m) := by
  obtain ⟨X,e⟩ := construct P ordinary gf st t large
  exact gauge_component P e hu hv h m

#print axioms tangent_triangular
#print axioms construct
#print axioms from_map
end AnyOrbit
end Prism
end Taylor
end HigherReconstruction.OddRoof
