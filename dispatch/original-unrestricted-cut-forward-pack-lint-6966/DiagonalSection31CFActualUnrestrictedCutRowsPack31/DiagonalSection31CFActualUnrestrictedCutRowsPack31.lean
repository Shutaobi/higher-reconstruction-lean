import HigherReconstruction.DiagonalSection31CFActualUnrestrictedCutRowSupport31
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

def unrestrictedCutRows31 (o : Labels I) (W : ℕ) (d a e : ℤ)
    (x : Weight.space k I W (d-1) (-(W:ℤ)*a+e))
    (hx : Grid.FirstKeySlice31 (d-a) a e x.val) : (source k I e ({a} : Set ℤ)).X d :=
  ⟨rows o x e, fun _ m => rows_width o x e m,
    fun n hn => unrestrictedCutRows_zero31 o W d a e x hx e n
      (Or.inr fun h => hn (Set.mem_singleton_iff.mpr h))⟩


theorem unrestrictedCutRows_val31 (o : Labels I) (W : ℕ) (d a e : ℤ)
    (x : Weight.space k I W (d-1) (-(W:ℤ)*a+e))
    (hx : Grid.FirstKeySlice31 (d-a) a e x.val) :
    (unrestrictedCutRows31 o W d a e x hx).val = rows o x e := rfl

#print axioms unrestrictedCutRows_val31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
