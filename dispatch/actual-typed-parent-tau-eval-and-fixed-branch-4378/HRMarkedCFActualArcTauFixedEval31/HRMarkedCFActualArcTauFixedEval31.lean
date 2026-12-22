import HigherReconstruction.HRMarkedCFActualArcTauWordEval31

/-! One actual fixed-colour summand of the same original parent word.
Its coefficients and degrees consume the exact same ordered branches
as the whole vertex tensor operator. -/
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

def cfActualArcFixedBody31 (P : Palette k I) (s : Axis b I → ℕ)
    (d : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I) :
    (l : List (Arc b m)) → (Fin l.length → Option I) → Exterior k I
  | [], _ => if s=0 then ((vertices b m).map x).prod else 0
  | a::l, c =>
      let r := c (0 : Fin (l.length+1))
      (s (a.1,r):k) • Weight.χ k (cfActualArcCrossSign31 a r s d) •
        cfActualArcFixedBody31 P (remaining s (a.1,r))
          (cfActualArcBody31 a r d) (cfActualArcCoord31 P a r x) l (fun i => c i.succ)

theorem cfActualTauArcFixed_eval31 (o : Weight.Labels I) (P : Palette k I)
    {s : Axis b I → ℕ} {d : Vertex b m → ℤ} {x : Inputs (Vertex b m) k I}
    (hs : Small s) (hx : Rated d x) (l : List (Arc b m)) (c : Fin l.length → Option I) :
    finish (Relabel.project o) (cfActualTauArcFixed31 o (total s d) l c (encoded o s x)) =
      cfActualArcFixedBody31 P s d x l c := by
  induction l generalizing s d x with
  | nil => rw [cfActualTauArcFixed31,LinearMap.id_apply,output,cfActualArcFixedBody31]
  | cons a l ih =>
    let r := c (0 : Fin (l.length+1))
    change finish (Relabel.project o)
      (((cfActualTauArcFixed31 o (cfActualTauArcAdvance31 (total s d) a r) l (fun i => c i.succ)).comp
        (cfActualTauArc31 o (total s d) a r)) (encoded o s x)) =
      (s (a.1,r):k) • Weight.χ k (cfActualArcCrossSign31 a r s d) •
        cfActualArcFixedBody31 P (remaining s (a.1,r))
          (cfActualArcBody31 a r d) (cfActualArcCoord31 P a r x) l (fun i => c i.succ)
    rw [LinearMap.comp_apply,cfActualArcTau_tensor31 o P a r s d x (realization o P) hs hx,
      map_smul,map_smul,map_smul,map_smul]
    by_cases hz : s (a.1,r) = 0
    · rw [hz,Nat.cast_zero,zero_smul,zero_smul]
    rw [cfActualArcTauDegree_advance31 a r s d (Nat.pos_of_ne_zero hz)]
    rw [ih (hs.step _) (cfActualArcCoord_rated31 P a r hx)]

#print axioms cfActualTauArcFixed_eval31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
