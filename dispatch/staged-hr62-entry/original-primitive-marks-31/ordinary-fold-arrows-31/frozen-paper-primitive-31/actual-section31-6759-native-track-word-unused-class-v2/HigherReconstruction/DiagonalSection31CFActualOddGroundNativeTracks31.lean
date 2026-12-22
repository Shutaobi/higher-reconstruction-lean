import HigherReconstruction.DiagonalSection31CFActualTrackHalfMatch31

/-! For every literal odd native ground word there are actual formal
axes, one per position, with the original word as the tracked base word.
On the chosen half assignment the same affine axis reads that word's
half period. This discharges the positional matching condition for a
real word, without postulating a matched chart or quotient. -/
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
variable {k I J : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators






def printedCFOddGroundNativeTracks31 (P : Palette k I) (w : List (E P)) :
    List (Track (Fin w.length) (E P)) :=
  List.ofFn (fun i : Fin w.length => (w.get i,MvPolynomial.X i))

def printedCFOddGroundHalfAssignment31 (P : Palette k I) (w : List (E P)) : Fin w.length → k :=
  fun i => -((w.get i).2:k)/2

omit [CharZero k] in
theorem printedCFOddGroundNativeTracks_word31 (P : Palette k I) (w : List (E P)) :
    (printedCFOddGroundNativeTracks31 P w).map Prod.fst = w := by
  simp only [printedCFOddGroundNativeTracks31,List.map_ofFn,Function.comp_def,List.ofFn_get]

theorem printedCFOddGroundNativeTracks_axis31 (P : Palette k I) (w : List (E P))
    (z : Track (Fin w.length) (E P)) (hz : z ∈ printedCFOddGroundNativeTracks31 P w) :
    MvPolynomial.eval (printedCFOddGroundHalfAssignment31 P w) (printedCFTrackAxisPolynomial31 P z) =
      (z.1.2:k)/2 := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hz
  change (w.get i,MvPolynomial.X i)=z at hi
  subst z
  simp only [printedCFTrackAxisPolynomial31,map_add,MvPolynomial.eval_C,MvPolynomial.map_X,
    MvPolynomial.eval_X,printedCFOddGroundHalfAssignment31]
  ring

omit [CharZero k] in
theorem printedCFTrackHalfMatch_ofAxis31 (P : Palette k I) (u : J → k)
    (W : List (Track J (E P)))
    (h : ∀ z ∈ W, MvPolynomial.eval u (printedCFTrackAxisPolynomial31 P z) = (z.1.2:k)/2) :
    printedCFTrackHalfMatch31 P u W (W.map Prod.fst) := by
  unfold printedCFTrackHalfMatch31
  induction W with
  | nil => exact .nil
  | cons x W ih =>
    exact .cons ⟨rfl,h x List.mem_cons_self⟩ (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem printedCFOddGroundNativeTracks_halfMatch31 (P : Palette k I) (w : List (E P)) :
    printedCFTrackHalfMatch31 P (printedCFOddGroundHalfAssignment31 P w)
      (printedCFOddGroundNativeTracks31 P w) w := by
  have h := printedCFTrackHalfMatch_ofAxis31 P (printedCFOddGroundHalfAssignment31 P w)
    (printedCFOddGroundNativeTracks31 P w) (printedCFOddGroundNativeTracks_axis31 P w)
  rw [printedCFOddGroundNativeTracks_word31] at h
  exact h

#print axioms printedCFOddGroundNativeTracks_word31
#print axioms printedCFOddGroundNativeTracks_axis31
#print axioms printedCFTrackHalfMatch_ofAxis31
#print axioms printedCFOddGroundNativeTracks_halfMatch31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
