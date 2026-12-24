import HigherReconstruction.PaperJoins.Sec031OriginalFirstTaylorFromActualMixedAndCliffordCuts
import HigherReconstruction.HHAngularCFTyped
import HigherReconstruction.OddRoofComplex

/-! Strictly distinguish the ordinary Clifford Q₂-cocycle equation from the
bar cocycle equation on the signed first Taylor component. The multiplier
below is the product in the actual Clifford algebra, not an abstract binary
operation or an assumed Stokes input. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap
open PolyComparison PolyComparison.Flow
open scoped Classical
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

def actualOrdinaryOddProduct31 (P : Palette k I) : Arrays P
  | [x,y] => P.odd.repr (P.odd x * P.odd y)
  | _ => 0

theorem original_move_actual_odd_product31 (P : Palette k I) :
    Unsuspend.move (wt true P.g) (mu₁ P) = actualOrdinaryOddProduct31 P := by
  change Unsuspend.shunt _ _ = _
  funext w
  match w with
  | [] | [_] | _::_::_::_ => simp [Unsuspend.shunt,mu₁,actualOrdinaryOddProduct31]
  | [x,y] =>
    simp only [Unsuspend.shunt,mu₁,actualOrdinaryOddProduct31,Unsuspend.twist,
      List.length_nil,List.length_cons,Nat.cast_succ,Nat.cast_zero,zero_add,
      mul_one,add_zero,mul_zero,← mul_smul]
    have h (a : ℤ) : koszulSign k a * koszulSign k a = (1 : k) := Weight.sign_square a
    rw [h,one_smul]

theorem original_move_odd_differential31 (P : Palette k I) {p : ℤ} {f : Arrays P}
    (gf : HigherReconstruction.Characteristic.ArrayGraded (wt true P.g) p f) :
    Unsuspend.move (wt true P.g) (δ (dg₁ P) p f) =
      -Unsuspend.Q₂ (wt true P.g) 1 p (actualOrdinaryOddProduct31 P)
        (Unsuspend.move (wt true P.g) f) := by
  have hm : HigherReconstruction.Characteristic.ArrayGraded (wt true P.g) 1 (mu₁ P) := by
    rw [← dg₁_m]
    exact (dg₁ P).grade
  have h := Unsuspend.move_bracket hm gf
  rw [original_move_actual_odd_product31,show Weight.χ k (1-1) = 1 by rfl,one_smul] at h
  simpa only [δ_eval,dg₁_m,differential] using h

/-- On *the original operator*, not a representative selected up to cohomology,
the correct test in ordinary coordinates is Q₂ against the true Clifford product.
In particular no closure for the raw unsuspended array in the bar complex is assumed. -/
theorem original_physical_odd_first_closed_iff31 {K : Type u} [Field K] [LinearOrder K]
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (j : Weight.Key I) (p : ℤ)
    (g : HigherReconstruction.Characteristic.ArrayGraded (wt true P.g) p (physicalOddCF31 A o P [j])) :
    δ (dg₁ P) p (Unsuspend.move (wt true P.g) (physicalOddCF31 A o P [j])) = 0 ↔
      Unsuspend.Q₂ (wt true P.g) 1 p (actualOrdinaryOddProduct31 P)
        (physicalOddCF31 A o P [j]) = 0 := by
  let U := physicalOddCF31 A o P [j]
  have gu : HigherReconstruction.Characteristic.ArrayGraded (wt true P.g) p (Unsuspend.move (wt true P.g) U) :=
    Unsuspend.shunt_graded (wt true P.g) p U g
  have e := original_move_odd_differential31 P gu
  have hh : Unsuspend.move (wt true P.g) (Unsuspend.move (wt true P.g) U) = U :=
    Unsuspend.shunt_twice (wt true P.g) U
  rw [hh] at e
  change δ (dg₁ P) p (Unsuspend.move (wt true P.g) U) = 0 ↔
    Unsuspend.Q₂ (wt true P.g) 1 p (actualOrdinaryOddProduct31 P) U = 0
  constructor
  · intro h
    rw [h,map_zero] at e
    exact neg_eq_zero.mp e.symm
  · intro h
    apply (Unsuspend.move (wt true P.g)).injective
    rw [e,h,neg_zero,map_zero]

#print axioms original_move_actual_odd_product31
#print axioms original_move_odd_differential31
#print axioms original_physical_odd_first_closed_iff31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
