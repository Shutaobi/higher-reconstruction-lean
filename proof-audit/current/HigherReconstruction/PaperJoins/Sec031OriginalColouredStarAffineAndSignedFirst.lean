import HigherReconstruction.DiagonalAngularStarGround
import HigherReconstruction.DiagonalAngularStarParity
import HigherReconstruction.PaperJoins.Sec031OriginalOddMoveWithActualPhysicalCut

/-! The actual coloured ground-star factor splits at every integer Laurent
power. After removing its Fourier factor the *only* surviving dependence on
the ground powers is a single Euler coordinate, or the constant one. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.FormalDiagonalHessian
open scoped BigOperators Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}

def groundResidual31 (P : Palette k I) : Option I → P.S → Exterior k I
  | none,x => x.val
  | some i,x => HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.D k i x.val

private theorem actual_ground_letter_split31 (P : Palette k I) (c : Option I)
    (x : P.S) (t : ℤ) :
    ((arrow c).hit k).act P (P.basic (x,t)) =
      period k (t-periodFlag c) •
        ((if c=none then (t:k) else 1) • groundResidual31 P c x) := by
  cases c with
  | none =>
    rw [hit,CF.logarithmic,if_pos rfl]
    change (t:k) • period k (t-1) • x.val = period k (t-1) • (t:k) • x.val
    exact smul_comm _ _ _
  | some i =>
    rw [hit,CF.exterior,P.basic_eq,if_neg (by simp)]
    change HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.D k i (period k t • x.val) = period k (t-0) • (1:k) • HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.D k i x.val
    rw [deriv_shift,sub_zero,one_smul]

omit [CharZero k] in
private theorem actual_scalar_word_product31 {A : Type} [Ring A] [Algebra k A]
    (a : Fin n → k) (b : Fin n → A) :
    (List.ofFn fun i => a i • b i).prod = (∏ i,a i) • (List.ofFn b).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,List.ofFn_succ,List.prod_cons,
      Fin.prod_univ_succ,ih (fun i => a i.succ) (fun i => b i.succ),
      smul_mul_assoc,mul_smul_comm,smul_smul]

/-- No assumptions about a simplex, cocycle or lifted cochain: these are
literally the hit operators in the original CF coloured graph. -/
theorem original_coloured_ground_star_factors31 (P : Palette k I) (c : Fin n → Option I)
    (x : Fin n → P.S) (t : Fin n → ℤ) :
    hitProduct P c (fun i => (x i,t i)) =
      period k ((∑ i,t i) - ∑ i,periodFlag (c i)) •
        ((∏ i, if c i=none then (t i:k) else 1) •
          (List.ofFn fun i => groundResidual31 P (c i) (x i)).prod) := by
  rw [hitProduct]
  simp_rw [actual_ground_letter_split31]
  rw [CF.Laurent_prod,Finset.sum_sub_distrib,actual_scalar_word_product31]

/- The original admissible colours contain exactly eta=0 or 1 ordinary
Laurent arrows. This is a total-degree bound, stronger than merely a
coordinatewise one; repeated exterior derivatives do not change it. -/
omit [CharZero k] in
theorem original_bound_colour_scalar31 (j : Weight.Key I) (c : Fin n → Option I)
    (hc : c ∈ Occurrence.colourings j n) (t : Fin n → k) :
    (∏ i, if c i=none then t i else 1) =
      if (none : Option I) ∈ j.s then
        ∑ i, if c i=none then t i else 0
      else 1 := by
  classical
  let J := Finset.univ.filter fun i : Fin n => c i=none
  have code := (Finset.mem_filter.mp hc).2.2
  change (J.card:ℤ) = Weight.eta j.s at code
  have mem (i : Fin n) : i ∈ J ↔ c i=none := by simp [J]
  by_cases h : (none : Option I) ∈ j.s
  · rw [Weight.eta,if_pos h] at code
    have one : J.card=1 := by exact_mod_cast code
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp one
    have iffAt (i : Fin n) : c i=none ↔ i=b := by
      rw [← mem i,hb,Finset.mem_singleton]
    simp [h,iffAt]
  · rw [Weight.eta,if_neg h] at code
    have zero : J.card=0 := by exact_mod_cast code
    have empty : J=∅ := Finset.card_eq_zero.mp zero
    have no (i : Fin n) : c i ≠ none := by
      intro hi
      have m := (mem i).2 hi
      simp [empty] at m
    simp [h,no]

/-- The actual integer-parameter factor in an admissible original graph;
the unidentified output vector is fixed, independent of all its periods. -/
theorem original_cf_coloured_star_affine_periods31 (P : Palette k I) (j : Weight.Key I)
    (c : Fin n → Option I) (hc : c ∈ Occurrence.colourings j n)
    (x : Fin n → P.S) (t : Fin n → ℤ) :
    hitProduct P c (fun i => (x i,t i)) =
      period k ((∑ i,t i) - ∑ i,periodFlag (c i)) •
        ((if (none : Option I) ∈ j.s then ∑ i, if c i=none then (t i:k) else 0 else 1) •
        (List.ofFn fun i => groundResidual31 P (c i) (x i)).prod) := by
  rw [original_coloured_ground_star_factors31,
    original_bound_colour_scalar31 j c hc (fun i => (t i:k))]

#print axioms original_cf_coloured_star_affine_periods31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap
open scoped Classical BigOperators


universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]

/-- Exact identification with the coloured graph formula first o P j,
rather than any chosen cohomologous model; this does not assume A5. -/
theorem original_signed_component_is_graph_first31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (j : Weight.Key I) (w : List (E P)) :
    koszulSign k (Unsuspend.twist (Unsuspend.susp P) w) • Unsuspend.component A o P [j] w =
      first o P j w := by
  have r := congrFun (congrFun (Unsuspend.raw9 o P A.volumes) [j]) w
  change top o P A.volumes [j] w =
    koszulSign k (Unsuspend.twist (Unsuspend.susp P) w) • Unsuspend.row9 o P A.volumes [j] w at r
  calc
    _ = koszulSign k (Unsuspend.twist (Unsuspend.susp P) w) • Unsuspend.row9 o P A.volumes [j] w := by
      rw [Unsuspend.component,if_neg (by simp),Grid.Sym.single]
    _ = top o P A.volumes [j] w := r.symm
    _ = first o P j w := congrFun (congrFun (all_slots A o P).symm [j]) w

#print axioms original_signed_component_is_graph_first31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
