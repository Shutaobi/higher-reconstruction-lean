import HigherReconstruction.HHAngularGraphAnalytic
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
open LinearRoof
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.DiagonalMixed

/-!
The integer W is auxiliary: for every W>1 the finite source bracket sum
contains exactly the same nonzero monomials. The statement below asks
for a single polynomial identity with no cut or tail.
-/
open Grid (lane deg pair)
open PolyComparison

def support₂ (o : Weight.Labels I) (k : Type) [Field k] (i j : Key I) : Finset (Key I) :=
  (lane I (W:=2) (by decide) (deg i+deg j)
    (Weight.wt 2 i+Weight.wt 2 j)).filter fun t => Weight.entry t (pair o k i j) ≠ 0

theorem support₂_iff (o : Weight.Labels I) (i j t : Key I) :
    t ∈ support₂ o k i j ↔ Weight.entry t (pair o k i j) ≠ 0 := by
  rw [support₂,Finset.mem_filter]
  exact and_iff_right_of_imp fun a =>
    (Grid.lane_iff _).mpr (Classical.byContradiction fun h => a (Grid.pair_slice (W:=2) o k i j t h))

def incoming (R : Grid.Table P) (o : Weight.Labels I) (l r : List (Key I)) : Arrays P :=
  match l with
  | [i,j] => ∑ t ∈ support₂ o k i j,Weight.entry t (pair o k i j) • R (t::r)
  | _ => 0

theorem incoming_eq (hw : 1 < W) (R : Grid.Table P) (o : Weight.Labels I)
    (l r : List (Key I)) : incoming R o l r = Grid.inside hw R o l r := by
  match l with
  | [] | [_] | _::_::_::_ => rfl
  | [i,j] =>
    rw [incoming,Grid.inside,Grid.reducePair]
    apply Finset.sum_subset
    · intro t ht
      exact (Grid.lane_iff hw).mpr (Classical.byContradiction fun h =>
        (support₂_iff o i j t).mp ht (Grid.pair_slice (W:=W) o k i j t h))
    intro t _ ht
    rw [not_ne_iff.mp (mt (support₂_iff o i j t).mpr ht),zero_smul]

def sourceBoundary (R : Grid.Table P) (o : Weight.Labels I) (j : Fin n → Key I) : Arrays P :=
  ∑ s : Finset (Fin n), Flow.koszul (fun i => Grid.atom k (j i)) s •
    incoming R o (Grid.sublist j s) (Grid.sublist j sᶜ)

theorem source_eq (hw : 1 < W) (R : Grid.Table P) (o : Weight.Labels I) (j : Fin n → Key I) :
    sourceBoundary R o j = Grid.RHS hw R o j := by
  simp only [sourceBoundary,Grid.RHS,incoming_eq hw]

variable [LinearOrder K]
namespace Charts
variable (C : Charts K P)

def PolynomialIdentity : Prop :=
  ∀ {n : ℕ} (j : Fin n → Key I), (∀ i,0 ≤ (j i).r) → ∀ w : List (E P),
    (∀ x ∈ w,0 ≤ x.2) → Grid.LHS C.map j w = sourceBoundary C.map C.labels j w

theorem stokes (hw : 1 < W) (h : C.PolynomialIdentity) : C.Stokes hw := by
  intro n j hj w hw'
  rw [← source_eq hw]
  exact h j hj w hw'

theorem all_laurent (h : C.PolynomialIdentity) (j : Fin n → Key I) :
    Grid.LHS C.map j = sourceBoundary C.map C.labels j := by
  have hw : 1 < (2:ℕ) := by decide
  rw [source_eq hw]
  exact Regular.stokes (P:=P) (R:=C.map) C.regular (C.stokes hw h) j

theorem all_dg (h : C.PolynomialIdentity) (hw : 1 < W) :
    (C.flow hw).DG C.labels := C.dg hw (C.stokes hw h)

end Charts
#print axioms support₂_iff
#print axioms incoming_eq
#print axioms source_eq
#print axioms Charts.stokes
#print axioms Charts.all_laurent
#print axioms Charts.all_dg
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
