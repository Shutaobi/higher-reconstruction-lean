import HigherReconstruction.DiagonalSection31CFActualTaylorHalfAt31

/-! A supported actual odd output label really arose from the original
finite column at one pre-shift, pre-doubling tag. Retain both the
precise tag and the nonzero polynomial (not just its parity). -/

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators

theorem printedCFActualTaylorHalfSupportLift31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (w : List (E P)) (z : E P)
    (hz : z ∈ (printedCFActualTaylorHalf31 A o P js w).support) :
    ∃ y : E P, (y.1,2*y.2+charge true w) = z ∧
      printedCFActualTaylorColumn31 A o P js (fun i => (w.get i).1) y ≠ 0 := by
  classical
  let a : Fin w.length → P.S := fun i => (w.get i).1
  let u : Fin w.length → k := fun i => ((w.get i).2:k)/2
  let x := printedCFFirstFiniteEval31 P u (printedCFActualTaylorColumn31 A o P js a)
  change z ∈ (koszulSign k (cross true P.g (List.ofFn w.get)) •
    shift (charge true (List.ofFn w.get)) (HigherReconstruction.Characteristic.Unfold.double x)).support at hz
  rw [List.ofFn_get] at hz
  have hz' := Finsupp.support_smul hz
  rw [HigherReconstruction.Characteristic.Unfold.shift,Finsupp.lmapDomain_apply] at hz'
  obtain ⟨y,hy,hyz⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz')
  rw [HigherReconstruction.Characteristic.Unfold.double,Finsupp.lmapDomain_apply] at hy
  obtain ⟨b,hb,hby⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
  have hbz : (b.1,2*b.2+charge true w) = z := by
    change (y.1,y.2+charge true w) = z at hyz
    change (b.1,2*b.2) = y at hby
    rw [← hby] at hyz
    exact hyz
  refine ⟨b,hbz,?_⟩
  have h := Finsupp.mem_support_iff.mp hb
  change printedCFFirstFiniteEval31 P u (printedCFActualTaylorColumn31 A o P js a) b ≠ 0 at h
  rw [printedCFFirstFiniteEval_at31] at h
  intro hn
  apply h
  change printedCFActualTaylorColumn31 A o P js a b = 0 at hn
  rw [hn,map_zero]

#print axioms printedCFActualTaylorHalfSupportLift31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
