import HigherReconstruction.HRMarkedCFActualTauArc31
import HigherReconstruction.HRMarkedCFActualArcRated31

/-! Evaluate one true original parent tau on the encoded tensor; it uses
the sequential target/body update, source stock and original Koszul
prefix. In the live branch the degree for the next arc is exact. -/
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
set_option maxHeartbeats 1550000

def cfActualArcCrossSign31 (a : Arc b m) (r : Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) : ℤ :=
  axisDegree r + (-axisDegree r)*prefixDegree s d a.2 +
    (-(1-axisDegree r)) * (prefixDegree s (cfActualArcBody31 a r d) (.inl a.1) +
      cfActualArcBody31 a r d (.inl a.1))

theorem cfActualArcTau_tensor31 (o : Weight.Labels I) (P : Palette k I)
    (a : Arc b m) (r : Option I) (s : Axis b I → ℕ) (d : Vertex b m → ℤ)
    (x : Inputs (Vertex b m) k I) (h : Realizes o P) (hs : Small s) (hx : Rated d x) :
    cfActualTauArc31 o (total s d) a r (encoded o s x) =
      (s (a.1,r):k) • Weight.χ k (cfActualArcCrossSign31 a r s d) •
        encoded o (remaining s (a.1,r)) (cfActualArcCoord31 P a r x) := by
  rw [cfActualTauArc31,LinearMap.smul_apply,LinearMap.comp_apply,cfActualArcTargetLift31 o P a r s x d h,
    map_smul,cfActualArcBody_total31]
  rw [dual_tensor o a.1 r hs (cfActualArcCoord_rated31 P a r hx)]
  simp only [← mul_smul]
  rw [cfActualArcCrossSign31,Weight.sign_sum,Weight.sign_sum]
  congr 1
  ring

omit [Fintype I] [DecidableEq I] in
theorem cfActualArcTauDegree_advance31 (a : Arc b m) (r : Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) (hs : 0<s (a.1,r)) :
    cfActualTauArcAdvance31 (total s d) a r =
      total (remaining s (a.1,r)) (cfActualArcBody31 a r d) := by
  funext v
  simp only [cfActualTauArcAdvance31,bump,total,cfActualArcBody31,cfActualArcDuals_spend31 a r s hs]
  ring

#print axioms cfActualArcTau_tensor31
#print axioms cfActualArcTauDegree_advance31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
