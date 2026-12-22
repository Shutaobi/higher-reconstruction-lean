import HigherReconstruction.HHAngularCFCrossing

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration



namespace Cross


variable (P : Palette k I) (G : Graph b m) (c : Colour b m I)

def applyCoord (x : Inputs (Vertex b m) k I) (e : Slot b m) : Inputs (Vertex b m) k I :=
  fun v => if G.dst e = v then ((flag (c e)).hit k).act P (x v) else x v

def values (x : Inputs (Vertex b m) k I) (l : List (Slot b m)) : Exterior k I :=
  Laurent.wedge P
    (fun v => (l.filter fun e => G.dst e = v).map fun e => (flag (c e)).hit k)
    (vertices b m) x

theorem values_cons (x : Inputs (Vertex b m) k I) (e : Slot b m) (l : List (Slot b m)) :
    values P G c x (e::l) = values P G c (applyCoord P G c x e) l := by
  unfold values Laurent.wedge
  apply congrArg List.prod
  apply List.map_congr_left
  intro v _
  by_cases h : G.dst e = v <;> simp [h,applyCoord,Laurent.incoming]

/-- Sequential evaluation on a pure tensor. The whole dual stock is tested
only after application of all differential operators, not before. -/
def run (a : Axis b I → ℕ) (d₀ : Vertex b m → ℤ)
    (x : Inputs (Vertex b m) k I) : List (Slot b m) → Exterior k I
  | [] => if a = 0 then ((vertices b m).map x).prod else 0
  | e::l =>
    (a (site G c e) : k) • Weight.χ k (crossing G c a d₀ e) •
      run (remaining a (site G c e)) (subtract G c d₀ e) (applyCoord P G c x e) l

theorem run_zero {a : Axis b I → ℕ} {l : List (Slot b m)}
    (u : consume a (l.map (site G c)) = 0) (d₀ : Vertex b m → ℤ)
    (x : Inputs (Vertex b m) k I) :
    run P G c a d₀ x l = 0 := by
  induction l generalizing d₀ x a with
  | nil =>
    rw [run,if_neg]
    intro h
    simp [consume,h] at u
  | cons e l ih =>
    rw [List.map_cons,consume] at u
    rw [run]
    rcases mul_eq_zero.mp u with h|h
    · rw [h,Nat.cast_zero,zero_smul]
    · rw [ih h,smul_zero,smul_zero]

def summed (d₀ : Vertex b m → ℤ) (l : List (Slot b m)) :=
  ∑ e ∈ l.toFinset, operator G c d₀ e

theorem run_live (d₀ : Vertex b m → ℤ) {a : Axis b I → ℕ} {l : List (Slot b m)}
    (s : Suffix l) (h : Fits G c a l) (u : consume a (l.map (site G c)) ≠ 0)
    (x : Inputs (Vertex b m) k I) :
    run P G c a (current G c d₀ l) x l =
      (consume a (l.map (site G c)):k) • Weight.χ k (summed G c d₀ l) •
        values P G c x l := by
  induction l generalizing a x with
  | nil =>
    simp only [List.map_nil,consume] at u
    have e : a = 0 := by by_contra ne; simp [ne] at u
    simp [run,e,consume,summed,values,Laurent.wedge,Laurent.incoming,Weight.χ]
  | cons e l ih =>
    rw [List.map_cons,consume] at u
    obtain ⟨ha,hu⟩ := mul_ne_zero_iff.mp u
    have t : subtract G c (current G c d₀ (e::l)) e = current G c d₀ l :=
      funext fun v => (current_step G c d₀ s v).symm
    have z : summed G c d₀ (e::l) = operator G c d₀ e + summed G c d₀ l := by
      rw [summed,summed,List.toFinset_cons,Finset.sum_insert
        (by simpa using (List.nodup_cons.mp s.unique).1)]
    rw [run,h.crossing_at s,t,ih s.step (h.step s (Nat.pos_of_ne_zero ha)) hu,
      List.map_cons,consume,Nat.cast_mul,z,Weight.sign_sum,values_cons]
    simp only [← mul_smul]
    congr 1
    ring

#print axioms values_cons
#print axioms run_zero
#print axioms run_live
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
