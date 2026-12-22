import HigherReconstruction.HRMarkedCFActualArcTauEncoded31
import HigherReconstruction.HRMarkedCFActualTauArcWord31
import HigherReconstruction.HHAngularCFMatrixCoord

/-! Evaluate the true original parent arc word on the same actual
encoded vertex tensor and projection. The dead branch is zero, and
the live branch updates its exact current degrees and original source
stock. No full top graph or synthetic coefficients are inserted. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison PolyComparison.Flow Grid.CFSource
open scoped BigOperators Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    {b m : ℕ}
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 180000

def cfActualArcProduct31 (P : Palette k I) (s : Axis b I → ℕ)
    (d : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I) : List (Arc b m) → Exterior k I
  | [] => if s=0 then ((vertices b m).map x).prod else 0
  | a::l => ∑ r : Option I,
      (s (a.1,r):k) • Weight.χ k (cfActualArcCrossSign31 a r s d) •
        cfActualArcProduct31 P (remaining s (a.1,r))
          (cfActualArcBody31 a r d) (cfActualArcCoord31 P a r x) l

theorem cfActualTauArcWord_eval31 (o : Weight.Labels I) (P : Palette k I)
    (h : Realizes o P) {s : Axis b I → ℕ} {d : Vertex b m → ℤ} {x : Inputs (Vertex b m) k I}
    (hs : Small s) (hx : Rated d x) (l : List (Arc b m)) :
    finish (Relabel.project o) (cfActualTauArcWord31 o (total s d) l (encoded o s x)) =
      cfActualArcProduct31 P s d x l := by
  induction l generalizing s d x with
  | nil => rw [cfActualTauArcWord31,LinearMap.id_apply,output,cfActualArcProduct31]
  | cons a l ih =>
    rw [cfActualTauArcWord31,LinearMap.sum_apply,map_sum,cfActualArcProduct31]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [LinearMap.comp_apply,cfActualArcTau_tensor31 o P a r s d x h hs hx,
      map_smul,map_smul,map_smul,map_smul]
    by_cases hz : s (a.1,r) = 0
    · rw [hz,Nat.cast_zero,zero_smul,zero_smul]
    rw [cfActualArcTauDegree_advance31 a r s d (Nat.pos_of_ne_zero hz)]
    rw [ih (hs.step _) (cfActualArcCoord_rated31 P a r hx)]

theorem cfActualTauArcWord_originalEval31 (o : Weight.Labels I) (P : Palette k I)
    {s : Axis b I → ℕ} {d : Vertex b m → ℤ} {x : Inputs (Vertex b m) k I}
    (hs : Small s) (hx : Rated d x) (l : List (Arc b m)) :
    finish (Relabel.project o) (cfActualTauArcWord31 o (total s d) l (encoded o s x)) =
      cfActualArcProduct31 P s d x l :=
  cfActualTauArcWord_eval31 o P (realization o P) hs hx l

#print axioms cfActualTauArcWord_eval31
#print axioms cfActualTauArcWord_originalEval31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
