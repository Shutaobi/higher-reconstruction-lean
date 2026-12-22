import HigherReconstruction.DiagonalSection31CFActualSignedFirstPieceSingleton31
import HigherReconstruction.DiagonalSection31CFActualUnrestrictedOddSingleton31

/-! The same printed odd half Taylor evaluated on an arbitrary exact
weight. Every sum uses the true formal source coordinates and is finite
before applying restriction. There is no positive-Grid truncation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge (Geometry)
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]
open scoped BigOperators

def printedCFActualSignedWeightFirst31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (p c : ℤ) :
    Weight.slice k I W p c →ₗ[k] Arrays P where
  toFun x := ∑ j ∈ Weight.exactFirstKeys31 I hW p c,
    Weight.entry j x.val • printedCFOriginalGridTable31 A o P true [j]
  map_add' x y := by
    simp only [Submodule.coe_add,map_add,add_smul,Finset.sum_add_distrib]
  map_smul' s x := by
    simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,map_smul,smul_assoc,Finset.smul_sum]

theorem printedCFActualSignedWeightFirst_mem31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (p c : ℤ) (x : Weight.slice k I W p c) :
    printedCFActualSignedWeightFirst31 A o P hW p c x ∈ plusC P p := by
  change (∑ j ∈ Weight.exactFirstKeys31 I hW p c,
    Weight.entry j x.val • printedCFOriginalGridTable31 A o P true [j]) ∈ _
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  have hd : Grid.deg j = p := ((Weight.mem_exactFirstKeys31 hW p c j).mp hj).1
  exact hd ▸ printedCFActualGridOddSingletonMem31 A o P j

theorem printedCFActualSignedWeightFirst_closed31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (p c : ℤ) (x : Weight.slice k I W p c) :
    dAt P .odd p (printedCFActualSignedWeightFirst31 A o P hW p c x) = 0 := by
  change dAt P .odd p (∑ j ∈ Weight.exactFirstKeys31 I hW p c,
    Weight.entry j x.val • printedCFOriginalGridTable31 A o P true [j]) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hd : Grid.deg j = p := ((Weight.mem_exactFirstKeys31 hW p c j).mp hj).1
  have hc := printedCFActualGridOddSingletonClosed31 A o P j
  rw [hd] at hc
  rw [map_smul,hc,smul_zero]

theorem printedCFActualSignedWeightFirst_restrict31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (d c : ℤ) (x : Weight.slice k I W (d-1) c) :
    let y : Weight.space k I W (d-1) c :=
      ⟨x.val,fun j hj => x.property j (fun ht => hj ⟨ht.1,le_of_eq ht.2.symm⟩)⟩
    restrict P (printedCFActualSignedWeightFirst31 A o P hW (d-1) c x) =
      Cut.firstPiece P o W c d y := by
  intro y
  change restrict P (∑ j ∈ Weight.exactFirstKeys31 I hW (d-1) c,
    Weight.entry j x.val • printedCFOriginalGridTable31 A o P true [j]) = _
  rw [Cut.signedFirstPieceExactMonomialSum31 P o hW d c x,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,printedCFActualGridOddAtSingleton31 A o P j]

#print axioms printedCFActualSignedWeightFirst31
#print axioms printedCFActualSignedWeightFirst_mem31
#print axioms printedCFActualSignedWeightFirst_closed31
#print axioms printedCFActualSignedWeightFirst_restrict31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
