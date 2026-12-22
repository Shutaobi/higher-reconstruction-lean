import HigherReconstruction.HHAngularCFCountAll
/-! At each actual ground point, the operator compiler hits in the
same order as the directed, graded tensor operator. -/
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

variable (D : Ground k m) (v : Slot D.b m → I) (P : Palette k I)

def received (i : Fin m) := (arrival D.frame (.inr i)).map v

theorem orders (i : Fin m) : collect i.val (wiring D v) = received D v i := by
  unfold collect wiring received arrival
  generalize reverseSlots D.b m = l
  induction l with
  | nil => rfl
  | cons e l ih =>
    by_cases h : D.target e = i
    · simp only [List.map_cons,List.filterMap_cons,h,↓reduceIte,List.filter_cons,D.ground,
        decide_true,ih]
    have ne : (D.target e).val ≠ i.val := mt Fin.ext h
    simp [D.ground,h,ne,ih]

theorem all_orders : columns m (wiring D v) = List.ofFn (received D v) := by
  apply List.ext_getElem
  · simp
  intro i h _
  have hi : i < m := by simpa using h
  rw [columns_get _ _ _ hi,List.getElem_ofFn]
  exact orders D v ⟨i,hi⟩

theorem receive_at (i : Fin m) (x : Exterior k I) :
    Laurent.incoming P x ((arrival D.frame (.inr i)).map fun e =>
      (flag (paintEdges D v e)).hit k) = Graph.hit (received D v i) x := by
  rw [received]
  generalize arrival D.frame (.inr i) = l
  induction l generalizing x with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons,List.map_cons,Graph.hit]
    exact ih _

theorem shift_hit (w : List I) (x : Exterior k I) (a : Periodic k) :
    Graph.hit w (a • x) = a • Graph.hit w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => rw [Graph.hit,Graph.hit,map_smul,ih]

theorem ordered_prod (w : Fin m → E P) (g : Fin m → List I) :
    (List.ofFn fun i => Graph.hit (g i) (P.basic (w i))).prod =
      period k (((List.ofFn w).map Prod.snd).sum) •
        Graph.run P (List.ofFn g) ((List.ofFn w).map Prod.fst) := by
  induction m with
  | zero =>
    change (1:Exterior k I) = (1:Periodic k) • (1:Exterior k I)
    rw [one_smul]
  | succ m ih =>
    rw [List.ofFn_succ,List.prod_cons,List.ofFn_succ,List.map_cons,List.sum_cons,
      List.ofFn_succ,List.map_cons,Graph.run,ih (fun i => w i.succ) (fun i => g i.succ),
      P.basic_eq]
    change Graph.hit _ (period k _ • _) * _ = _
    rw [shift_hit,smul_mul_assoc,mul_smul_comm,← mul_smul,periods]

#print axioms orders
#print axioms all_orders
#print axioms receive_at
#print axioms shift_hit
#print axioms ordered_prod
end Flags
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
