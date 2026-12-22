import HigherReconstruction.DiagonalAngularFaceSingletonJoin
import HigherReconstruction.HHBarCharResidual
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
namespace HigherReconstruction.ContactFormal.HKR.CF.Coefficients
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Residual
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000
variable {k h I : Type} [Field k] [Field h] [Fintype I] [DecidableEq I] (f : k →+* h)

def pmap : Periodic k →+* Periodic h := AddMonoidAlgebra.mapRangeRingHom ℤ f

def map : Exterior k I →+* Exterior h I := reduce (I:=I) (pmap f)

theorem period_eq (j : ℤ) : pmap f (period k j) = period h j := by
  simp [pmap,period]

omit [Fintype I] [DecidableEq I] in
theorem period_smul (j : ℤ) (z : Exterior k I) :
    map (I:=I) f (period k j • z) = period h j • map (I:=I) f z := by
  rw [map,reduce_smul,period_eq]

omit [Fintype I] [DecidableEq I] in
theorem scalar_smul (r : k) (z : Exterior k I) :
    map (I:=I) f (r • z) = f r • map (I:=I) f z := by
  rw [← IsScalarTower.algebraMap_smul (Periodic k) r z, map,reduce_smul,
    ← IsScalarTower.algebraMap_smul (Periodic h) (f r) (reduce (pmap f) z)]
  congr 1
  change pmap f (AddMonoidAlgebra.single 0 r) = AddMonoidAlgebra.single 0 (f r)
  simp [pmap]

omit [Fintype I] in
theorem theta_eq (i : I) : map (I:=I) f (theta k i) = theta h i := by
  rw [map,theta,reduce_ι]
  congr 1
  funext j
  by_cases a : j = i <;> simp [Pi.single_apply,a]

theorem wedge_eq (l : List I) : map (I:=I) f (wedge k l) = wedge h l := by
  induction l with
  | nil => exact map_one (map (I:=I) f)
  | cons i l ih => rw [wedge_cons,map_mul,theta_eq,ih,wedge_cons]

variable [CharZero k] [CharZero h]

theorem derivative_word (i : I) (w : List I) :
    map (I:=I) f (D k i (wedge k w)) = D h i (map (I:=I) f (wedge k w)) := by
  induction w with
  | nil => change map (I:=I) f (D k i 1) = D h i (map (I:=I) f 1)
           rw [map_one (map (I:=I) f),D_one,D_one,map_zero]
  | cons j w ih =>
    rw [wedge_cons,D_cons,map_sub (map (I:=I) f),map_mul,theta_eq,ih,map_mul,theta_eq,D_cons]
    by_cases a : i = j <;> simp [a]

theorem derivative (P : Palette k I) (i : I) (z : Exterior k I) :
    map (I:=I) f (D k i z) = D h i (map (I:=I) f z) := by
  have e := P.basic.linearCombination_repr z
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at e
  rw [← e]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul,scalar_smul,scalar_smul,map_smul,P.basic_eq,show P.even b = period k b.2 • b.1.val from rfl,← P.word_eq b.1]
  have d (j : ℤ) (x : Exterior k I) :
      D k i (period k j • x) = period k j • D k i x := (Graph.diff k i).map_smul _ _
  have e (j : ℤ) (x : Exterior h I) :
      D h i (period h j • x) = period h j • D h i x := (Graph.diff h i).map_smul _ _
  rw [d,period_smul,period_smul,e,derivative_word]

#print axioms scalar_smul
#print axioms wedge_eq
#print axioms derivative
end HigherReconstruction.ContactFormal.HKR.CF.Coefficients
end


