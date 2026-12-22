import HigherReconstruction.OddRoofPolyCut
import HigherReconstruction.DiagonalSection31CFActualFixedFirstGridSlice31

/-! Recover the original same-scale formal source of a single ordinary
HKR cut, with no weight lower bound imported from the positive filtration.
The coefficient recuperation remembers both original bidegrees. -/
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

def unrestrictedSourceEmbed31 (W : ℕ) (d a e : ℤ) (x : (source k I e ({a} : Set ℤ)).X d) :
    (tailSource k I W (-(W:ℤ)*a+e)).X d :=
  fun t => if h : t=e then ⟨x.val,by
      subst t
      refine ⟨x.property.1,fun n hn => x.property.2 n ?_⟩
      intro ha
      apply hn
      have ha' := Set.mem_singleton_iff.mp ha
      change -(W:ℤ)*a+e ≤ -(W:ℤ)*(d-(n:ℤ))+e
      rw [ha']⟩ else 0

theorem unrestrictedSourceEmbed_at31 (W : ℕ) (d a e : ℤ) (x : (source k I e ({a} : Set ℤ)).X d)
    (t : ℤ) (n : ℕ) :
    (unrestrictedSourceEmbed31 W d a e x t).val n = if t=e then x.val n else 0 := by
  by_cases ht : t=e
  · subst t
    rw [unrestrictedSourceEmbed31,dif_pos rfl,if_pos rfl]
  · rw [unrestrictedSourceEmbed31,dif_neg ht,if_neg ht]
    rfl

def unrestrictedSourcePoly31 (o : Labels I) (W : ℕ) (d a e : ℤ)
    (x : (source k I e ({a} : Set ℤ)).X d) :
    Weight.space k I W (d-1) (-(W:ℤ)*a+e) :=
  (cutEquiv o W (-(W:ℤ)*a+e) d).symm (unrestrictedSourceEmbed31 W d a e x)

theorem unrestrictedSourcePoly_cut31 (o : Labels I) (W : ℕ) (d a e : ℤ)
    (x : (source k I e ({a} : Set ℤ)).X d) :
    cutEquiv o W (-(W:ℤ)*a+e) d (unrestrictedSourcePoly31 o W d a e x) =
      unrestrictedSourceEmbed31 W d a e x :=
  LinearEquiv.apply_symm_apply _ _

theorem unrestrictedSourcePoly_slice31 (o : Labels I) (W : ℕ) (d a e : ℤ)
    (x : (source k I e ({a} : Set ℤ)).X d) :
    Grid.FirstKeySlice31 (d-a) a e (unrestrictedSourcePoly31 o W d a e x).val := by
  intro j hj
  obtain ⟨⟨⟨n,m⟩,b⟩,rfl⟩ := decode_surjective j
  change Weight.entry (key m b) (unrestrictedSourcePoly31 o W d a e x).val ≠ 0 at hj
  let y := unrestrictedSourcePoly31 o W d a e x
  have he := Weight.fits y (key m b) hj
  have hd : Weight.deg (key m b).s (key m b).r = d-1 := he.1
  have hrows :
      rows o y (α m b) n = (unrestrictedSourceEmbed31 W d a e x (α m b)).val n := by
    have read := cut_read o W (-(W:ℤ)*a+e) d y (α m b)
    have hy : cutEquiv o W (-(W:ℤ)*a+e) d y = unrestrictedSourceEmbed31 W d a e x :=
      unrestrictedSourcePoly_cut31 o W d a e x
    rw [hy] at read
    exact congrFun read.symm n
  have hnz : rows o y (α m b) n ≠ 0 := by
    intro hz
    have hread := rows_component o y (α m b) m b
    rw [hz] at hread
    change (joint o k).repr 0 b = component o d (α m b) y.val m b at hread
    rw [map_zero,Finsupp.zero_apply,component,if_pos rfl] at hread
    have hs : Weight.χ k (orient o d (key m b)) ≠ 0 := by
      unfold Weight.χ
      split <;> simp
    exact hj ((mul_eq_zero.mp hread.symm).resolve_left hs)
  rw [hrows,unrestrictedSourceEmbed_at31] at hnz
  have ha' : α m b = e := by
    by_contra h
    exact hnz (if_neg h)
  rw [if_pos ha'] at hnz
  have hn : d-(n:ℤ) = a := by
    by_contra h
    exact hnz (x.property.2 n fun t => h (Set.mem_singleton_iff.mp t))
  change Weight.arity (key m b).s (key m b).e.degree = d-a ∧
    Weight.deg (key m b).s (key m b).r + 1 - Weight.arity (key m b).s (key m b).e.degree = a ∧
    Weight.exteriorChange (key m b).s (key m b).e.degree = e
  rw [key_arity,key_change,hd,ha']
  omega

#print axioms unrestrictedSourceEmbed_at31
#print axioms unrestrictedSourcePoly_cut31
#print axioms unrestrictedSourcePoly_slice31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
