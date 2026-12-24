import HigherReconstruction.PaperJoins.Sec031OriginalPhysicalOddPrenormalizedAndPostShiftWithEmpty
import HigherReconstruction.HHAngularCFShuffle
import HigherReconstruction.OddRoofMC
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






open Finset
set_option maxHeartbeats 1000000

/-- The arity-zero augmented chart is not the n=0 formula for an uncurved
Taylor map. It is the associativity of the original physical Clifford product. -/
theorem actual_original_odd_CF_seven_nullary31 (A:Star.Analytic K k) (o:Weight.Labels I)
    (P:Palette k I) (X:Fin 0→Weight.Key I) :
    actual_odd_post_seven31 A o P X=
      Unsuspend.pre (physicalOddCF31 A o P) (Grid.CFSource.B o k) X := by
  classical
  let R:=genuineOriginalSuspendedOddRow31 A o P
  let B : List (Weight.Key I)→List (Weight.Key I)→Arrays P := fun a b=>
    Weight.χ k (Grid.index a-1) • br P .odd (Grid.index a) (Grid.index b) (R a) (R b)
  have rb : R []=mu₁ P := genuine_actual_zeroth_shifted_odd_row_is_its_DG_multiplication31 A o P
  have degree0 : Grid.index ([]:List (Weight.Key I))=1 := by simp [Grid.index]
  have bz : B [] []=0 := by
    dsimp only [B]
    rw [degree0,rb,←Taylor.dg₁_m]
    change Weight.χ k (1-1) • Taylor.bracket (wt true P.g) 1 1 (dg₁ P).m (dg₁ P).m=0
    rw [Taylor.base_square,smul_zero]
  have word0 (s:Finset (Fin 0)) : Grid.sublist X s=[] := by
    have se : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i=>Fin.elim0 i)
    rw [se,Stokes.sublist_empty]
  have all : (∑s:Finset (Fin 0), koszul (fun i=>Grid.atom k (X i)) s • B (Grid.sublist X s) (Grid.sublist X sᶜ))=0 := by
    apply Finset.sum_eq_zero
    intro s _
    rw [word0 s,word0 sᶜ,bz,smul_zero]
  have shifted : originalShiftedOddOuter31 A o P X = 0 := by
    change (2:k)⁻¹ • Grid.Sym.orderedFaces X B=0
    rw [show Grid.Sym.orderedFaces X B=0 from (Grid.Sym.signed_sum k X B).symm.trans all,smul_zero]
  have pre : Stokes.source R o X = 0 := by
    unfold Stokes.source
    exact Finset.sum_eq_zero (fun q _=>Fin.elim0 q.val.1)
  have h := actual_both_converted_CF7_sides_have_the_same_negative_sign31 A o P X
  apply (Unsuspend.move (wt true P.g)).injective
  rw [h.1,h.2,shifted,pre]

#print axioms actual_original_odd_CF_seven_nullary31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
