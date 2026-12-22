import HigherReconstruction.DiagonalSection31CFActualTrackedAxisPolynomial31

/-! A literal match between existing tracked inputs and their odd
ground letters. It states only their exterior coordinates and the values
of the same affine periods, position by position. Its restrictions never
change the ordering of the word or identify repeated ground positions. -/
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
variable {k I J : Type} [Field k] [Fintype I] [DecidableEq I]


open scoped BigOperators





def printedCFTrackHalfMatch31 (P : Palette k I) (u : J → k)
    (m : List (Track J (E P))) (w : List (E P)) : Prop :=
  List.Forall₂ (fun x y => x.1.1=y.1 ∧
    MvPolynomial.eval u (printedCFTrackAxisPolynomial31 P x) = (y.2:k)/2) m w

theorem printedCFTrackHalfMatch_ext31 (P : Palette k I) (u : J → k)
    {m : List (Track J (E P))} {w : List (E P)} (h : printedCFTrackHalfMatch31 P u m w) :
    (m.map Prod.fst).map Prod.fst = w.map Prod.fst := by
  unfold printedCFTrackHalfMatch31 at h
  induction h with
  | nil => rfl
  | @cons x y m w hxy _ ih => simp only [List.map_cons,hxy.1,ih]

theorem printedCFTrackHalfMatch_sum31 (P : Palette k I) (u : J → k)
    {m : List (Track J (E P))} {w : List (E P)} (h : printedCFTrackHalfMatch31 P u m w) :
    (m.map (fun x => MvPolynomial.eval u (printedCFTrackAxisPolynomial31 P x))).sum =
      (w.map (fun y => (y.2:k)/2)).sum := by
  unfold printedCFTrackHalfMatch31 at h
  induction h with
  | nil => rfl
  | @cons x y m w hxy _ ih => simp only [List.map_cons,List.sum_cons,hxy.2,ih]

private theorem printedCFForall₂Get31 {X Y : Type*} {R : X → Y → Prop}
    {xs : List X} {ys : List Y} (h : List.Forall₂ R xs ys)
    (n : ℕ) (hx : n<xs.length) (hy : n<ys.length) :
    R (xs.get ⟨n,hx⟩) (ys.get ⟨n,hy⟩) := by
  induction h generalizing n with
  | nil => exact (Nat.not_lt_zero _ hx).elim
  | @cons x y xs ys hxy _ ih =>
    cases n with
    | zero => exact hxy
    | succ n => exact ih n (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

theorem printedCFTrackHalfMatch_get31 (P : Palette k I) (u : J → k)
    {m : List (Track J (E P))} {w : List (E P)} (h : printedCFTrackHalfMatch31 P u m w)
    (i : Fin (m.map Prod.fst).length) :
    let hn : (m.map Prod.fst).length=w.length := by
      simpa only [List.length_map] using congrArg List.length (printedCFTrackHalfMatch_ext31 P u h)
    ((w.get (Fin.cast hn i)).2:k)/2 =
      MvPolynomial.eval u (printedCFTrackAxisPolynomial31 P
        (m.get ⟨i.val,by simpa only [List.length_map] using i.isLt⟩)) := by
  intro hn
  let q : Fin m.length := ⟨i.val,by simpa only [List.length_map] using i.isLt⟩
  have hr : (m.get q).1.1 = (w.get (Fin.cast hn i)).1 ∧
      MvPolynomial.eval u (printedCFTrackAxisPolynomial31 P (m.get q)) =
        ((w.get (Fin.cast hn i)).2:k)/2 :=
    printedCFForall₂Get31 h i.val q.isLt (Fin.cast hn i).isLt
  exact hr.2.symm

theorem printedCFTrackHalfMatch_append31 (P : Palette k I) (u : J → k)
    {l r : List (Track J (E P))} {lo ro : List (E P)}
    (hl : printedCFTrackHalfMatch31 P u l lo) (hr : printedCFTrackHalfMatch31 P u r ro) :
    printedCFTrackHalfMatch31 P u (l++r) (lo++ro) := by
  unfold printedCFTrackHalfMatch31 at hl hr ⊢
  induction hl with
  | nil => exact hr
  | @cons x y l lo hxy _ ih => exact .cons hxy ih

#print axioms printedCFTrackHalfMatch_ext31
#print axioms printedCFTrackHalfMatch_sum31
#print axioms printedCFTrackHalfMatch_get31
#print axioms printedCFTrackHalfMatch_append31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
