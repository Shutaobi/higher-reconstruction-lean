import HROriginalKMSecondPivotPair
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Ordered union of all five original v-side second pivots

At each successor attach the next actual pivot along its specified
reciprocal principal open in the immediately previous pivot. The five
given charts remain an actual open cover and their original morphisms to
old v descend to one map. Non-adjacent overlap identification with the
entire original graph needs the actual reduction to adjacent overlaps;
this file constructs the chain union and its exact cover, not that
remaining comparison.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondVChain

open W4Universal UniversalResidual HROriginalSecondPivotSpec HROriginalSecondPivotPair

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

attribute [local instance] pairLeft_open pairRight_open

structure Stage (n : ℕ) where
  scheme : Scheme.{u}
  projection : scheme ⟶ Spec (.of (OldVChart K))
  chartMap : ∀ (i : Fin 5) (_ : i.val ≤ n), (Spec (.of (EAt K i)) ⟶ scheme)
  chartOpen : ∀ (i : Fin 5) (hi : i.val ≤ n), IsOpenImmersion (chartMap i hi)
  chartBase : ∀ (i : Fin 5) (hi : i.val ≤ n), chartMap i hi ≫ projection = pivotToV K i
  cover : ∀ x : scheme, ∃ (i : Fin 5) (hi : i.val ≤ n) (y : Spec (.of (EAt K i))), (chartMap i hi).base y = x

def initial : Stage K 0 where
  scheme := Spec (.of (EAt K 0))
  projection := pivotToV K 0
  chartMap i hi := eqToHom (congrArg (fun r : Fin 5 => Spec (.of (EAt K r))) (Fin.ext (by omega)))
  chartOpen := by
    intro i hi
    infer_instance
  chartBase := by
    intro i hi
    have e : i = 0 := Fin.ext (by omega)
    subst i
    simp
  cover := by
    intro x
    exact ⟨0, Nat.le_refl 0, x, by simp⟩

def attach (n : ℕ) (hn : n + 1 < 5) (P : Stage K n) : Stage K (n + 1) := by
  let i : Fin 5 := ⟨n, by omega⟩
  let j : Fin 5 := ⟨n + 1, hn⟩
  have hij : i ≤ j := Nat.le_succ n
  let f := pairLeft K i j hij ≫ P.chartMap i (Nat.le_refl n)
  let g := pairRight K i j
  letI : IsOpenImmersion (P.chartMap i (Nat.le_refl n)) := P.chartOpen i (Nat.le_refl n)
  letI : IsOpenImmersion f := inferInstanceAs
    (IsOpenImmersion (pairLeft K i j hij ≫ P.chartMap i (Nat.le_refl n)))
  letI : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion (pairRight K i j))
  have hBase : f ≫ P.projection = g ≫ pivotToV K j := by
    change (pairLeft K i j hij ≫ P.chartMap i (Nat.le_refl n)) ≫ P.projection = _
    rw [Category.assoc, P.chartBase]
    exact pair_legs_same_old_v K i j hij
  let p := descend f g P.projection (pivotToV K j) hBase
  let c : ∀ (k : Fin 5) (_ : k.val ≤ n + 1), (Spec (.of (EAt K k)) ⟶ glued f g) := fun k hk =>
    if h : k.val ≤ n then P.chartMap k h ≫ includeChart f g false
    else
      eqToHom (congrArg (fun t : Fin 5 => Spec (.of (EAt K t))) (show k = j by
        apply Fin.ext
        have hj : j.val = n + 1 := rfl
        omega)) ≫ includeChart f g true
  refine ⟨glued f g, p, c, ?_, ?_, ?_⟩
  · intro k hk
    by_cases h : k.val ≤ n
    · haveI := P.chartOpen k h
      haveI := includeChart_open f g false
      simp only [c, dif_pos h]
      infer_instance
    · haveI := includeChart_open f g true
      simp only [c, dif_neg h]
      infer_instance
  · intro k hk
    by_cases h : k.val ≤ n
    · simp only [c, dif_pos h, Category.assoc, p, descend_left]
      exact P.chartBase k h
    · have e : k = j := Fin.ext (by have hj : j.val = n + 1 := rfl; omega)
      subst k
      simp only [c, dif_neg h, Category.assoc, p, descend_right, eqToHom_refl, Category.id_comp]
  · intro x
    obtain ⟨b, y, hy⟩ := charts_cover f g x
    cases b with
    | false =>
      obtain ⟨k, hk, z, hz⟩ := P.cover y
      refine ⟨k, Nat.le_trans hk (Nat.le_succ n), z, ?_⟩
      simp only [c, dif_pos hk, Scheme.comp_base_apply, hz]
      exact hy
    | true =>
      refine ⟨j, Nat.le_refl (n + 1), y, ?_⟩
      have h : ¬j.val ≤ n := Nat.not_succ_le_self n
      simp only [c, dif_neg h, eqToHom_refl, Category.id_comp]
      exact hy

def orderedStage (n : ℕ) (hn : n < 5) : Stage K n :=
  match n with
  | 0 => initial K
  | n + 1 => attach K n hn (orderedStage K n (by omega))

abbrev allFive : Stage K 4 := orderedStage K 4 (by decide)

theorem allFive_open (i : Fin 5) :
    IsOpenImmersion ((allFive K).chartMap i (by omega)) :=
  (allFive K).chartOpen _ _

theorem allFive_read_base (i : Fin 5) :
    (allFive K).chartMap i (by omega) ≫ (allFive K).projection = pivotToV K i :=
  (allFive K).chartBase _ _

theorem allFive_cover (x : (allFive K).scheme) :
    ∃ (i : Fin 5) (hi : i.val ≤ 4) (y : Spec (.of (EAt K i))),
      ((allFive K).chartMap i hi).base y = x :=
  (allFive K).cover x

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondVChain

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondVChain

#print axioms allFive_open
#print axioms allFive_read_base
#print axioms allFive_cover
