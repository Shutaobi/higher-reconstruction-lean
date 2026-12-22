import HigherReconstruction.DiagonalSection31CFActualExactWeightSourceFromCut31

/-! Read a given actual pure formal Laurent polyvector in one exact
ordinary source cut. This is inverse at each genuine coefficient
to the previously constructed whole cut-to-polyvector map. -/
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

def unrestrictedCutRows31 (o : Labels I) (W : ℕ) (d a e : ℤ)
    (x : Weight.space k I W (d-1) (-(W:ℤ)*a+e))
    (hx : Grid.FirstKeySlice31 (d-a) a e x.val) : (source k I e ({a} : Set ℤ)).X d :=
  ⟨rows o x e, fun n m => rows_width o x e m,
    fun n hn => unrestrictedCutRows_zero31 o W d a e x hx e n
      (Or.inr fun h => hn (Set.mem_singleton_iff.mpr h))⟩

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
    rfl
  · rw [if_neg h,unrestrictedCutRows_zero31 o W d a e x hx t n (Or.inl h)]

theorem unrestrictedCutRows_roundTrip31 (o : Labels I) (W : ℕ) (d a e : ℤ)
    (x : Weight.space k I W (d-1) (-(W:ℤ)*a+e))
    (hx : Grid.FirstKeySlice31 (d-a) a e x.val) :
    unrestrictedSourcePoly31 o W d a e (unrestrictedCutRows31 o W d a e x hx) = x := by
  apply (cutEquiv o W (-(W:ℤ)*a+e) d).injective
  rw [unrestrictedSourcePoly_cut31,unrestrictedCutRows_embed31]

#print axioms unrestrictedCutRows_zero31
#print axioms unrestrictedCutRows_embed31
#print axioms unrestrictedCutRows_roundTrip31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
