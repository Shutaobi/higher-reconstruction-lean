import HigherReconstruction.DiagonalSection31CFActualUnrestrictedExactFirstSlice31
import HigherReconstruction.DiagonalSection31CFActualOriginalOddGridTail31

/-! On each positive original homogeneous bidegree, the complete Taylor
rule's first component is the exact unfiltered coefficient sum of the
same signed odd atoms. This comparison never replaces the whole completed
positive filtration by a single-slice complex. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.ContactFormal.Series (Poly)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]
open scoped BigOperators

theorem printedCFActualFilteredFirst_same_exactWeight31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W) (p c : ℤ) (hc : 1 ≤ c)
    (x : Weight.slice k I W p c) :
    Grid.extend hW (printedCFOriginalGridTable31 A o P true) [(p,x.val)] =
      printedCFActualSignedWeightFirst31 A o P hW p c x := by
  classical
  funext w
  let m := cutoff I W p w.length
  let R := printedCFOriginalGridTable31 A o P true
  have hL : Grid.extend hW R [(p,x.val)] w =
      ∑ j ∈ Grid.keys I hW p m, Weight.entry j x.val • R [j] w := by
    change Grid.eval hW (cutoff I W (out ([(p,x.val)] : Word k I)) w.length) R [(p,x.val)] w = _
    rw [out_one,Grid.oneLetterEval31,Finset.sum_apply]
    simp only [Pi.smul_apply,m]
  rw [hL]
  change (∑ j ∈ Grid.keys I hW p m, Weight.entry j x.val • R [j] w) =
    (∑ j ∈ Weight.exactFirstKeys31 I hW p c, Weight.entry j x.val • R [j]) w
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply]
  by_cases hcm : c ≤ (m:ℤ)
  · symm
    apply Finset.sum_subset
    · intro j hj
      obtain ⟨hd,hw⟩ := (Weight.mem_exactFirstKeys31 hW p c j).mp hj
      exact Grid.mem_keys.mpr ⟨hd,by simpa only [hw] using hc,by simpa only [hw] using hcm⟩
    · intro j _ hj
      have h0 : Weight.entry j x.val = 0 := x.property j
        (fun h => hj ((Weight.mem_exactFirstKeys31 hW p c j).mpr h))
      rw [h0,zero_smul]
  · have h₀ (j : Key I) (hj : j ∈ Grid.keys I hW p m) : Weight.entry j x.val = 0 :=
      x.property j fun hf => hcm (by simpa only [hf.2] using (Grid.mem_keys.mp hj).2.2)
    have h₁ (j : Key I) (hj : j ∈ Weight.exactFirstKeys31 I hW p c) : R [j] w = 0 := by
      obtain ⟨hd,hw⟩ := (Weight.mem_exactFirstKeys31 hW p c j).mp hj
      have hrow := printedCFActualTaylorHalfPositiveTail31 A o P W [j] (List.cons_ne_nil _ _)
      have he : R [j] = printedCFActualTaylorHalf31 A o P [j] :=
        printedCFOriginalGridTable_pos31 A o P true [j] (List.cons_ne_nil _ _)
      have hIndex : Grid.index [j] = p := by
        simp only [Grid.index,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
          sub_add_cancel,Grid.deg,hd]
      have hDepth : Grid.depth W [j] = c := by simp [Grid.depth,hw]
      rw [← he,hIndex,hDepth] at hrow
      exact word_vanish P (tail_mono P (by omega : (m:ℤ)+1 ≤ c) hrow) w le_rfl
    rw [Finset.sum_eq_zero (fun j hj => by rw [h₀ j hj,zero_smul]),
      Finset.sum_eq_zero (fun j hj => by rw [h₁ j hj,smul_zero])]

#print axioms printedCFActualFilteredFirst_same_exactWeight31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
