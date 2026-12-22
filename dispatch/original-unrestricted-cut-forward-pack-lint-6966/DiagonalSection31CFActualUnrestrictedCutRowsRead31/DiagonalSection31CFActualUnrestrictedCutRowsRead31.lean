import HigherReconstruction.DiagonalSection31CFActualUnrestrictedCutRowsPack31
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

theorem unrestrictedCutRows_embed31 (o : Labels I) (W : ℕ) (d a e : ℤ)
    (x : Weight.space k I W (d-1) (-(W:ℤ)*a+e))
    (hx : Grid.FirstKeySlice31 (d-a) a e x.val) :
    unrestrictedSourceEmbed31 W d a e (unrestrictedCutRows31 o W d a e x hx) =
      cutEquiv o W (-(W:ℤ)*a+e) d x := by
  funext t
  apply Subtype.ext
  funext n
  rw [unrestrictedSourceEmbed_at31,cut_read]
  by_cases h : t=e
  · subst t
    rw [if_pos rfl]
    exact congrFun (unrestrictedCutRows_val31 o W d a e x hx) n
  · rw [if_neg h,unrestrictedCutRows_zero31 o W d a e x hx t n (Or.inl h)]

theorem unrestrictedCutRows_roundTrip31 (o : Labels I) (W : ℕ) (d a e : ℤ)
    (x : Weight.space k I W (d-1) (-(W:ℤ)*a+e))
    (hx : Grid.FirstKeySlice31 (d-a) a e x.val) :
    unrestrictedSourcePoly31 o W d a e (unrestrictedCutRows31 o W d a e x hx) = x := by
  apply (cutEquiv o W (-(W:ℤ)*a+e) d).injective
  rw [unrestrictedSourcePoly_cut31,unrestrictedCutRows_embed31]


#print axioms unrestrictedCutRows_embed31
#print axioms unrestrictedCutRows_roundTrip31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
