import HigherReconstruction.DiagonalSection31CFActualExactFirstCutRead31
import HigherReconstruction.DiagonalSection31CFActualUnrestrictedEvenCutLift31
import HigherReconstruction.DiagonalSection31CFActualOddSliceRelativeBoundary31

/-! In the actual unrestricted normalized E₁ Hochschild complex,
the exact printed first Taylor on each original same Laurent cut
lifts all cycles and detects boundaries. No weight-positivity nor
named analytic A.5 input is used in this first-coefficient statement. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.HKR.CF.Array
  (unrestrictedEvenSlice31 unrestrictedEvenSlice_membership31 evenSliceSigned31
    unrestrictedEvenCut_lift31 unrestrictedEvenCut_detect31)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem printedCFActualOddCutFirst_lift31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d a e : ℤ) (f : Arrays P)
    (hf : f ∈ oddC P d) (hs : Slice P true (d+1-a) a e f) (hz : dAt P .odd d f = 0) :
    ∃ x : (Cut.source k I e ({a} : Set ℤ)).X (d+1),
      ∃ h ∈ oddC P (d-1), Slice P true (d-a) a e h ∧
        printedCFActualExactFirstAtCut31 A o P (d+1) a e x + dAt P .odd (d-1) h = f := by
  let y : unrestrictedEvenSlice31 P (d+1) a e :=
    ⟨restrict P f,(unrestrictedEvenSlice_membership31 P (d+1) a e _).mpr
      ⟨by simpa only [add_sub_cancel_right] using rest_mem P hf,slice_restrict P hs⟩⟩
  have hy : dAt P .even d y.val = 0 := by
    change dAt P .even d (restrict P f) = 0
    exact ((projection_every_tail P 2 0).chain d f).trans (by rw [hz,map_zero])
  obtain ⟨x,b,hb⟩ := unrestrictedEvenCut_lift31 P d a e y hy
  let G := printedCFActualExactFirstAtCut31 A o P (d+1) a e x
  have hG := printedCFActualExactFirstAtCut_mem31 A o P (d+1) a e x
  change G ∈ plusC P (d+1-1) ∧ Slice P true (d+1-a) a e G ∧ dAt P .odd (d+1-1) G = 0 at hG
  rw [add_sub_cancel_right] at hG
  have hPi : restrict P G =
    (evenSliceSigned31 P (d+1) a e ((Cut.first P e ({a} : Set ℤ)).app (d+1) x)).val :=
      printedCFActualExactFirstAtCut_restrict31 A o P (d+1) a e x
  have hb' : dAt P .even (d-1) b.val = restrict P (f-G) := by
    rw [map_sub]
    change _ = y.val - restrict P G
    rw [hPi,← hb,add_sub_cancel_left]
  obtain ⟨ht,hbt⟩ := (unrestrictedEvenSlice_membership31 P d a e b.val).mp b.property
  have hbSlice : Slice P false ((d+1-a)-1) a e b.val := by
    rw [show d+1-a-1 = d-a by omega]
    exact hbt
  have hclosed : dAt P .odd d (f-G) = 0 := by
    rw [map_sub,hz,hG.2.2,sub_zero]
  obtain ⟨t,ht₁,ht₂,ht₃⟩ := actualOddSliceRelativeBoundary31 P
    ((oddC P d).sub_mem hf hG.1.1) (actualSlice_sub31 P hs hG.2.1) hclosed ht hbSlice hb'
  rw [show d+1-a-1 = d-a by omega] at ht₂
  refine ⟨x,t,ht₁,ht₂,?_⟩
  change G + dAt P .odd (d-1) t = f
  rw [ht₃]
  abel

theorem printedCFActualOddCutFirst_detect31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (d a e : ℤ) (x : (Cut.source k I e ({a} : Set ℤ)).X (d+1))
    (h : Arrays P) (hf : h ∈ oddC P (d-1)) (hs : Slice P true (d-a) a e h)
    (he : printedCFActualExactFirstAtCut31 A o P (d+1) a e x = dAt P .odd (d-1) h) :
    x = 0 := by
  let b : unrestrictedEvenSlice31 P d a e :=
    ⟨restrict P h,(unrestrictedEvenSlice_membership31 P d a e _).mpr
      ⟨rest_mem P hf,slice_restrict P hs⟩⟩
  apply unrestrictedEvenCut_detect31 P d a e x b
  rw [← printedCFActualExactFirstAtCut_restrict31 A o P (d+1) a e x,he]
  exact ((projection_every_tail P 2 0).chain (d-1) h).symm

#print axioms printedCFActualOddCutFirst_lift31
#print axioms printedCFActualOddCutFirst_detect31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
