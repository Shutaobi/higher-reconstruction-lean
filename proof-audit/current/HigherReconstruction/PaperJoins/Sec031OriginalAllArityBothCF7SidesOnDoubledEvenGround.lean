import HigherReconstruction.PaperJoins.Sec031ActualAllOriginalTwoBlockQTwoEmbedding
import HigherReconstruction.HHAngularCFDictionary
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow



section sums
variable {α S : Type}

/- Linear combinations of the literal unprojected even-word embedding. -/
omit [CharZero k] in
private theorem original_embedded_finsum31 (q : Finset α)
    (f h : α→Taylor.Co k (S×ℤ)) (hh : ∀ i∈q,rel twice zeroQ 0 (f i) (h i)) :
    rel twice zeroQ 0 (∑ i∈q,f i) (∑ i∈q,h i) := by
  classical
  intro w
  have z : koszulSign k (0:ℤ)=1 := rfl
  simp only [deg_zero,zero_add,z,one_smul,Finset.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have e := hh i hi w
  simpa only [deg_zero,zero_add,z,one_smul] using e
end sums

/-- The same two-block 1/2, the same ordered shuffles, the actual odd
unsuspended bracket, and the named signed CF row at each source block. -/
def actual_odd_post_seven31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {n : ℕ} (j : Fin n→Weight.Key I) : Arrays P :=
  (2:k)⁻¹ • Grid.Sym.orderedFaces (P:=P) j (fun a b =>
    Unsuspend.Q₂ (wt true P.g) (Grid.index a) (Grid.index b)
      (physicalOddCF31 A o P a) (physicalOddCF31 A o P b))

/-- The actual two sides of equation (7) commute separately with the full
even-word inclusion. No vanishing/cocycle or Seven/A5 premise here. -/
theorem original_CF7_both_physical_sides_embed31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) {n : ℕ}
    (X : Fin n→Weight.Key I) :
    rel twice zeroQ 0 (Unsuspend.post (Unsuspend.component A o P) X)
      (actual_odd_post_seven31 A o P X) ∧
    rel twice zeroQ 0 (Unsuspend.pre (Unsuspend.component A o P) (Grid.CFSource.B o k) X)
      (Unsuspend.pre (physicalOddCF31 A o P) (Grid.CFSource.B o k) X) := by
  classical
  constructor
  · unfold Unsuspend.post actual_odd_post_seven31 Grid.Sym.orderedFaces
    apply Taylor.rel.smul
    apply original_embedded_finsum31
    intro x hx
    apply Taylor.rel.smul
    exact original_all_two_source_blocks_embed_Qtwo31 A o P _ _
  · unfold Unsuspend.pre
    apply original_embedded_finsum31
    intro p hp
    apply Taylor.rel.smul
    apply original_embedded_finsum31
    intro t ht
    apply Taylor.rel.smul
    exact original_all_ordinary_rows_embed31 A o P _

/-- CF A5 is used *only* on its published even polynomial domain. At
every positive original source arity, its actual all-even-ground image in
the original odd Clifford output is the real Eq.(7), not just a projection. -/
theorem actual_odd_CF7_on_every_doubled_polynomial_word31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (A5 : Unsuspend.PropositionA5 A o P) {n : ℕ} (hn : 0<n)
    (X : Fin n→Weight.Key I) (hx : ∀ i,0≤(X i).r)
    (w : List (E P)) (hw : ∀ a∈w,0≤a.2) :
    actual_odd_post_seven31 A o P X (w.map twice) =
      Unsuspend.pre (physicalOddCF31 A o P) (Grid.CFSource.B o k) X (w.map twice) := by
  obtain ⟨a,b⟩ := original_CF7_both_physical_sides_embed31 A o P X
  have l := a w
  have r := b w
  have z : koszulSign k (0:ℤ)=1 := rfl
  rw [deg_zero,zero_add,z,one_smul] at l r
  rw [←l,←r,A5 hn X hx w hw]

#print axioms original_CF7_both_physical_sides_embed31
#print axioms actual_odd_CF7_on_every_doubled_polynomial_word31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
