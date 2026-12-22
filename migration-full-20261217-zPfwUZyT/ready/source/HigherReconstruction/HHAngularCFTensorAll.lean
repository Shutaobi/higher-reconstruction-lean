import HigherReconstruction.HHAngularCFTensor
/-! Remove the auxiliary multi-source ticket compiler. The resulting
formula uses the same top-degree angular tensor operation as the
mixed formula, in the preferred outgoing-flag frame. -/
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
namespace Cubic
variable {G : Graph b m} {c : Colour b m I} {j : Fin (b+1) → Key I}

open HigherReconstruction.ContactFormal.BarAdjacent
open Star.Occurrence
namespace Flags
variable {V : Type*} [AddCommMonoid V]

variable [LinearOrder K] (D : Ground k m) (P : Palette k I)
  (o : Weight.Labels I) (μ : Volumes K k)
  (js : List (Key I)) (w : List (E P))

def atLength (e : js.length = D.b+1) (i : Fin (D.b+1)) : Key I :=
  js.get (Fin.cast e.symm i)

theorem length_eq (e : js.length = D.b+1) : List.ofFn (atLength D js e) = js := by
  rw [List.ofFn_congr e.symm]
  conv_rhs => rw [← List.ofFn_get js]
  apply congrArg List.ofFn
  funext i
  simp [atLength]

def literal (w : Fin m → E P) : Exterior k I :=
  if e : js.length = D.b+1 then directSheet D P o (atLength D js e) w μ else 0

theorem allLengths (w : Fin m → E P) (h : Program.Cubic js)
    (q : serial D.ordering = reverseSlots D.b m) :
    move false P.g (degree (wt false P.g) (List.ofFn w) + Geometry.index js)
      (piece P μ (js.map CubicSector.neutral) ((List.ofFn w).map Prod.fst) D) =
        P.basic.repr (literal D P o μ js w) := by
  rw [literal]
  split
  · rename_i e
    have r : Large (atLength D js e) := by
      rw [large_iff,length_eq];exact h
    have l := sheet D P o (atLength D js e) w μ r q
    rw [length_eq] at l
    exact l
  · rename_i e
    have r : piece P μ (js.map CubicSector.neutral) ((List.ofFn w).map Prod.fst) D = 0 := by
      apply sum_eq_zero
      intro a _
      refine if_neg fun he => e ?_
      rw [← List.length_map (f:=CubicSector.neutral),← he,marks_size]
    rw [r,map_zero,map_zero]

def geometric : Letters k (E P) :=
  P.basic.repr (∑ s : Admissible w.length,literal (item k s) P o μ js w.get)

theorem all_edges (h : Program.Cubic js) :
    groundRead P js w μ = geometric P o μ js w := by
  rw [groundRead,emission,geometric,map_sum,map_sum]
  apply sum_congr rfl
  intro s _
  have u := allLengths (item k s) P o μ js w.get h (preferred_serial _)
  rw [List.ofFn_get] at u
  exact u

#print axioms length_eq
#print axioms allLengths
#print axioms all_edges
end Flags
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
