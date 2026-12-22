import HigherReconstruction.HHAngularCFMatrixStep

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
namespace Matrix
open Grid.CFSource

variable {o : Weight.Labels I} {P : Palette k I} (G : Graph b m)

theorem iterate_eval (h : Realizes o P) {a : Axis b I → ℕ} {x : Inputs (Vertex b m) k I}
    {d₀ : Vertex b m → ℤ} (ha : Small a) (hx : Rated d₀ x) (l : List (Slot b m)) :
    finish (Relabel.project o) (iterate o G (total a d₀) l (encoded o a x)) =
      product P G a d₀ x l := by
  induction l generalizing a d₀ x with
  | nil => rw [iterate,LinearMap.id_apply,output,product]
  | cons e l ih =>
    rw [iterate,LinearMap.sum_apply,map_sum,product]
    apply sum_congr rfl
    intro r _
    rw [LinearMap.comp_apply,tensor_step G e r h ha hx,map_smul,map_smul,map_smul,map_smul]
    by_cases nz : a (G.src e,r) = 0
    · rw [nz,Nat.cast_zero,zero_smul,zero_smul]
    rw [advance_eq G r e a d₀ (Nat.pos_of_ne_zero nz)]
    rw [ih (ha.step _) (Rated.step P G r e hx)]

variable (j : Fin (b+1) → Key I)

def degrees (w : Fin m → E P) : Vertex b m → ℤ :=
  Sum.elim (fun i => Grid.deg (j i)+1) (Taylor.internal P false ∘ w)

theorem initial_degrees (w : Fin m → E P) :
    degrees j w = total (stock (profile j)) (exactDegree P j w) := by
  funext v
  rcases v with i|i
  · simp only [degrees,total,exactDegree,Sum.elim_inl,duals,stock,profile,
      aero,Grid.deg,Weight.deg,Weight.theta]
    unfold Weight.eta
    split <;> simp only [Int.toNat_one,Int.toNat_zero,Nat.cast_one,Nat.cast_zero] <;> ring
  · simp [degrees,total,duals,exactDegree]

theorem read_original (h : Realizes o P) (w : Fin m → E P) :
    finish (Relabel.project o) (iterate o G (degrees j w) (reverseSlots b m) (start o P j w)) =
      Weight.χ k (eulerMove o (profile j)) •
        product P G (stock (profile j)) (exactDegree P j w) (sample o j w) (reverseSlots b m) := by
  rw [initial_degrees,enter,map_smul,map_smul,
    iterate_eval G h (stock_small _) (initial_rated P o j w)]

#print axioms iterate_eval
#print axioms initial_degrees
#print axioms read_original
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
