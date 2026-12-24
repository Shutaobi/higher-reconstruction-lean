import HigherReconstruction.PaperJoins.Sec031OriginalOddMoveWithActualPhysicalCut
import HigherReconstruction.PaperJoins.Sec031ActualOriginalCliffordAllSourceGradings
import HigherReconstruction.DiagonalNormalSingleton
import HigherReconstruction.PaperJoins.Sec031OriginalPhysicalCliffordProductAndMovedDifferential

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow


private theorem native_odd_double_push31 {F S : Type} [Field F] (z : S×ℤ →₀ F) :
    push twice zeroQ z = double z := by
  classical
  have sign0 : koszulSign F (0:ℤ) = 1 := rfl
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a c => simp only [push_single,zeroQ,sign0,mul_one,double_single,twice]

/-- Stronger than the projection identity: the full original signed operator,
not its projection, at every doubled word is the literal extension of its
even graph value. All source lists and all output PBW letters. -/
theorem native_signed_CF_actual_even_embedding31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (X : List (Weight.Key I)) :
    rel twice zeroQ 0 (Unsuspend.move (Unsuspend.susp P) (Unsuspend.component A o P X))
      (Unsuspend.move (wt true P.g) (physicalOddCF31 A o P X)) := by
  intro w
  have z0 : koszulSign k (0:ℤ)=1 := rfl
  rw [deg_zero,zero_add,z0,one_smul]
  have he : physicalOddCF31 A o P X (w.map twice) = double (Unsuspend.component A o P X w) :=
    physicalOdd_evenInputs31 A o P X w
  change push twice zeroQ (koszulSign k (Unsuspend.twist (Unsuspend.susp P) w) •
      Unsuspend.component A o P X w) =
    koszulSign k (Unsuspend.twist (wt true P.g) (w.map twice)) • physicalOddCF31 A o P X (w.map twice)
  rw [map_smul,native_odd_double_push31,actual_twice_twist31,he]

/-- Every j, not only the Euler subfamily: all coordinates of its *actual*
odd signed coboundary vanish on all even ground words, including negative
powers and arbitrary PBW exterior letters. No projection of the output. -/
theorem genuine_whole_odd_defect_vanishes_all_even_words31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (j : Weight.Key I) (w : List (E P)) :
    (δ (dg₁ P) (Weight.deg j.s j.r) (Unsuspend.move (wt true P.g)
      (physicalOddCF31 A o P [j]))) (w.map twice) = 0 := by
  let p := Weight.deg j.s j.r
  let F := Unsuspend.move (wt true P.g) (physicalOddCF31 A o P [j])
  have exactEven : Unsuspend.move (Unsuspend.susp P) (Unsuspend.component A o P [j]) =
      Cut.singleton P o j := original_signed_singleton_is_cut31 A o P j
  have embed : rel twice zeroQ 0 (Cut.singleton P o j) F := by
    rw [← exactEven]
    exact native_signed_CF_actual_even_embedding31 A o P [j]
  have compat := embed.differentials (mu_base P) (doubled_degree P.g) p
  have closed : differential (wt false P.g) (mu₀ P) p (Cut.singleton P o j) = 0 := by
    rw [← dg₀_m,← δ_eval]
    exact Cut.singleton_closed P o j
  rw [closed] at compat
  have z := compat w
  have sgn : koszulSign k (0:ℤ)=1 := rfl
  rw [deg_zero,zero_add,sgn,one_smul] at z
  change (δ (dg₁ P) p F) (w.map twice) = 0
  rw [δ_eval,dg₁_m,← z]
  exact map_zero _

/-- Genuine ordinary Hochschild Q₂ vanishes at every complete even word
with zero output in the entire odd Clifford algebra, not just after restriction. -/
theorem original_full_QTwo_all_even_PBW_words31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (j : Weight.Key I) (w : List (E P)) :
    (Unsuspend.Q₂ (wt true P.g) 1 (Weight.deg j.s j.r)
      (actualOrdinaryOddProduct31 P) (physicalOddCF31 A o P [j])) (w.map twice) = 0 := by
  let p := Weight.deg j.s j.r
  let f := physicalOddCF31 A o P [j]
  let g := wt true P.g
  have fine : HigherReconstruction.Characteristic.ArrayGraded g p f := by
    simpa [p,g,f,Grid.index] using original_physical_odd_all_graded31 A o P [j]
  have e := original_move_odd_differential31 P (Unsuspend.shunt_graded g p f fine)
  have twiceMove : Unsuspend.move g (Unsuspend.move g f) = f := Unsuspend.shunt_twice g f
  change Unsuspend.move g (δ (dg₁ P) p (Unsuspend.move g f)) =
      -Unsuspend.Q₂ g 1 p (actualOrdinaryOddProduct31 P) (Unsuspend.move g (Unsuspend.move g f)) at e
  rw [twiceMove] at e
  have atW := congrFun e (w.map twice)
  change koszulSign k (Unsuspend.twist g (w.map twice)) •
    ((δ (dg₁ P) p (Unsuspend.move g f)) (w.map twice)) =
      -((Unsuspend.Q₂ g 1 p (actualOrdinaryOddProduct31 P) f) (w.map twice)) at atW
  have ez : (δ (dg₁ P) p (Unsuspend.move g f)) (w.map twice) = 0 :=
    genuine_whole_odd_defect_vanishes_all_even_words31 A o P j w
  rw [ez,smul_zero] at atW
  exact neg_eq_zero.mp atW.symm

#print axioms genuine_whole_odd_defect_vanishes_all_even_words31
#print axioms original_full_QTwo_all_even_PBW_words31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
