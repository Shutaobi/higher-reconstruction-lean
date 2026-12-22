import HigherReconstruction.DiagonalSection31CFActualExactWeightSourceFromCut31
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge (Geometry)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open HigherReconstruction.OddRoof.DiscChart.Weight.CellLink
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
open scoped Classical

theorem unrestrictedCutRows_zero31 (o : Labels I) (W : ℕ) (d a e : ℤ)
    (x : Weight.space k I W (d-1) (-(W:ℤ)*a+e))
    (hx : Grid.FirstKeySlice31 (d-a) a e x.val) (t : ℤ) (n : ℕ)
    (hn : t ≠ e ∨ d-(n:ℤ) ≠ a) : rows o x t n = 0 := by
  apply Subtype.ext
  funext m
  apply (joint o k).repr.injective
  change (joint o k).repr ((rows o x t n).val m) = (joint o k).repr 0
  rw [map_zero]
  apply Finsupp.ext
  intro b
  rw [rows_component,Finsupp.zero_apply,component]
  split
  · rename_i ht
    by_contra h
    obtain ⟨hN,_,hE⟩ := hx (key m b) (right_ne_zero_of_mul h)
    change Weight.arity (key m b).s (key m b).e.degree = d-a at hN
    change Weight.exteriorChange (key m b).s (key m b).e.degree = e at hE
    rw [key_arity] at hN
    rw [key_change,ht] at hE
    exact hn.elim (fun h' => h' hE) (fun h' => h' (by omega))
  · rfl


#print axioms unrestrictedCutRows_zero31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
