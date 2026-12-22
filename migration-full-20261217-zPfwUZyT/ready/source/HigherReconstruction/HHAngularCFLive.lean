import HigherReconstruction.HHAngularCFRun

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
variable (a : Profile b I) (d₀ : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I)

theorem vanish (h : ¬binds G c a) :
    run P G c (stock a) d₀ x (reverseSlots b m) = 0 :=
  run_zero P G c ((debit G c a).trans (if_neg h)) d₀ x

theorem live (h : binds G c a) :
    run P G c (stock a) d₀ x (reverseSlots b m) =
      (Fintype.card (Choices G c) : k) • Weight.χ k (∑ e,operator G c d₀ e) •
        values P G c x (reverseSlots b m) := by
  have f : consume (stock a) (schedule G c) = Fintype.card (Choices G c) :=
    (debit G c a).trans (if_pos h)
  have ne : consume (stock a) (schedule G c) ≠ 0 := by
    rw [f]; exact Fintype.card_pos.ne'
  have y := run_live P G c d₀ full (initial_fits G c a h) ne x
  rw [initial_charge,summed,full_slots] at y
  exact y.trans (by rw [← f];rfl)

variable [LinearOrder K] (o : Weight.Labels I)
variable (j : Fin (b+1) → Key I) (w : Fin m → E P) (v : Measure K k b m)

def globalPhase (m : ℕ) : ℤ :=
  eulerMove o (profile j) +
    ((∑ i,(Grid.deg (j i)+1))-1) * (m:ℤ) - exchanges b m

/-- Every colouring, before checking any outgoing incidences. -/
def ordered (s : Top b m) : Exterior k I :=
  (v.weight (frame s) * Weight.χ k (globalPhase o j m)) •
    run P (frame s) c (stock (profile j)) (exactDegree P j w)
      (sample o j w) (reverseSlots b m)

theorem ordered_eq (s : Top b m) :
    ordered P c o j w v s =
      if binds (frame s) c (profile j) then Unsuspend.term9 o P j w v s c else 0 := by
  unfold ordered
  split
  · rename_i h
    rw [live _ _ _ _ _ _ h]
    simp only [Unsuspend.term9,Unsuspend.tensorExponent,values,arrival,← mul_smul]
    have f (i : Fin (b+1)) :
        originalDegree (frame s) c (exactDegree P j w) i = Grid.deg (j i)+1 := h.total_degree w i
    have t : ∑ i,originalDegree (frame s) c (exactDegree P j w) i =
        ∑ i,(Grid.deg (j i)+1) := sum_congr rfl fun i _ => f i
    rw [t]
    unfold globalPhase
    congr 1
    rw [show eulerMove o (profile j) +
          (((∑ i,(Grid.deg (j i)+1))-1)*(m:ℤ) +
            ∑ e,operator (frame s) c (exactDegree P j w) e - exchanges b m) =
          eulerMove o (profile j) + (((∑ i,(Grid.deg (j i)+1))-1)*(m:ℤ)) - exchanges b m +
            ∑ e,operator (frame s) c (exactDegree P j w) e by ring, Weight.sign_sum (k:=k)
              (eulerMove o (profile j) + _ - _)]
    ring
  · rename_i h; rw [vanish _ _ _ _ _ _ h,smul_zero]

#print axioms vanish
#print axioms live
#print axioms ordered_eq
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
