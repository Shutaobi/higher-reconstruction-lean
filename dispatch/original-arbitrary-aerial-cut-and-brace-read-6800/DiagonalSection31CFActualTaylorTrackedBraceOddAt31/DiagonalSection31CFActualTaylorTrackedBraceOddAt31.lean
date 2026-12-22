import HigherReconstruction.DiagonalSection31CFActualTaylorTrackedBracePolynomial31
import HigherReconstruction.DiagonalSection31CFActualTaylorTrackedCutOddAt31
import HigherReconstruction.DiagonalSection31CFActualOddGroundNativeTracks31

/-! Native odd comparison for a full original brace on the same tracked
ground frame. Once the EXACT ordered native cuts are summed, the only
remaining phase is the single original whole-word crossing.  No
Cattaneo–Felder equation is assumed in this computation. -/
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





open scoped BigOperators


theorem printedCFActualTaylorTrackedBraceOddAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js ks : List (Key I)) (W : List (Track J (E P)))
    (u : J → k) (v : P.S) (t : ℤ)
    (hAxis : ∀ z ∈ W, MvPolynomial.eval u (printedCFTrackAxisPolynomial31 P z) = (z.1.2:k)/2) :
    let w := W.map Prod.fst
    HigherReconstruction.OddRoof.Taylor.brace (wt true P.g) (printedCFActualTaylorHalf31 A o P js)
      [(Grid.index ks,printedCFActualTaylorHalf31 A o P ks)] w (v,2*t+charge true w) =
      koszulSign k (cross true P.g w) *
        MvPolynomial.eval u (printedCFActualTaylorTrackedBracePolynomial31 A o P js ks W v t) := by
  intro w
  have hwMap : HigherReconstruction.OddRoof.Taylor.allCuts w =
      (HigherReconstruction.OddRoof.Taylor.allCuts W).map (fun c =>
        (c.1.map Prod.fst,c.2.1.map Prod.fst,c.2.2.map Prod.fst)) :=
    HigherReconstruction.OddRoof.Taylor.cuts_map Prod.fst W
  rw [HigherReconstruction.OddRoof.Taylor.originalOneBraceScalarCuts31,hwMap,List.map_map,
    printedCFActualTaylorTrackedBracePolynomial31,map_list_sum,List.map_map]
  let s := koszulSign k (cross true P.g w)
  let f := fun c : List (Track J (E P)) × List (Track J (E P)) × List (Track J (E P)) =>
    MvPolynomial.eval u (printedCFActualTaylorTrackedCutPolynomial31 A o P js ks c.1 c.2.1 c.2.2 v t)
  calc
    _ = ((HigherReconstruction.OddRoof.Taylor.allCuts W).map fun c => s*f c).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      rintro ⟨l,m,r⟩ hc
      have hw := HigherReconstruction.OddRoof.Taylor.cuts_eq hc
      have hl := printedCFTrackHalfMatch_ofAxis31 P u l (fun q hq => hAxis q
        (by rw [← hw]; exact List.mem_append.mpr (Or.inl hq)))
      have hm := printedCFTrackHalfMatch_ofAxis31 P u m (fun q hq => hAxis q
        (by rw [← hw]; exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hq)))))
      have hr := printedCFTrackHalfMatch_ofAxis31 P u r (fun q hq => hAxis q
        (by rw [← hw]; exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hq)))))
      have he : l.map Prod.fst ++ (m.map Prod.fst ++ r.map Prod.fst) = w := by
        simpa only [w,List.map_append] using congrArg (fun T : List (Track J (E P)) =>
          T.map Prod.fst) hw
      have h := printedCFActualTaylorTrackedCutOddAt31 A o P js ks l m r _ _ _ u hl hm hr v t
      dsimp only at h
      rw [he] at h
      simpa only [s,f,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finset_sum_apply,
        Finsupp.smul_apply,smul_eq_mul] using h
    _ = _ := by
      have h (L : List (List (Track J (E P)) × List (Track J (E P)) × List (Track J (E P)))) :
          (L.map (fun z => s*f z)).sum = s*(L.map f).sum := by
        induction L with
        | nil => simp
        | cons x L ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
      exact h _

#print axioms printedCFActualTaylorTrackedBraceOddAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
