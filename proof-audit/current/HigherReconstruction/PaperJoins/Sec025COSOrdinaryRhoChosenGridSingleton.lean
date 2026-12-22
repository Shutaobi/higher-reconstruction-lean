import HigherReconstruction.PaperJoins.Sec025OriginalCOSHomCoordinates
import HigherReconstruction.PaperJoins.Sec025COSOriginalInsertionCutSigns
import HigherReconstruction.PaperJoins.Sec025OriginalManyCOSAdapter

/-! Actual ordinary COS Taylor components on original homogeneous labels.
The first component is the ONE specified cycle-valued ordinary map, not a
second map endowed with a compatibility assumption. No COS theorem is
postulated here and no class bijectivity of a newly manufactured map is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable

open PointRecovery.Morita DiagonalTower DiagonalClasses DiagonalEnriched
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical

variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ}
  {C : Category.{0,0,1} k} {objects : O → C.Obj}

/-- The source tensor of r ordinary labels has degree Σ(g(a)+1);
the ordinary Taylor component has degree 1-r. -/
def cosOrdinaryTaylorDegree21 (g : A → ℤ) (w : List A) : ℤ :=
  degree (fun a => g a + 1) w + 1 - (w.length : ℤ)

private theorem ordinaryDegree21 (g : A → ℤ) (w : List A) :
    cosOrdinaryTaylorDegree21 g w = degree g w + 1 := by
  have h : degree (fun a => g a + 1) w = degree g w + (w.length : ℤ) := by
    induction w with
    | nil => simp [degree]
    | cons a w ih =>
      have hl : ((a :: w).length : ℤ) = (w.length : ℤ) + 1 := by simp
      have hg : degree g (a :: w) = g a + degree g w := by simp [degree]
      have hu : degree (fun b => g b + 1) (a :: w) =
          (g a + 1) + degree (fun b => g b + 1) w := by simp [degree]
      rw [hl,hg,hu,ih]
      omega
  unfold cosOrdinaryTaylorDegree21
  rw [h]
  omega

private def retagCell21 {i j : O} {n t : ℤ} (h : n = t)
    (v : cell C objects i j n) : cell C objects i j t := h ▸ v

private theorem retagZero21 {i j : O} {n t : ℤ} (h : n = t) :
    retagCell21 (C:=C) (objects:=objects) (i:=i) (j:=j) h 0 = 0 := by
  subst t
  rfl

private def firstAtomAt21 {i j : O} (a : HomLabel H i j) (n : ℤ)
    (h : labels H g i j a = n - 1) : (zeroCode k (labels H g i j)).X n :=
  ⟨Finsupp.single a 1,Finsupp.single_mem_supported k _ h⟩

private def homOfSingleton21 {i j : O} (a : A) (p : H.Path i j [a]) : HomLabel H i j :=
  let t : H.Path (H.source a) (H.target a) [a] := .cons rfl rfl (.nil _)
  ⟨a,ends t p (by simp)⟩

/-- Basis evaluations of the *ordinary* higher maps from one external
functor, before the (1.1) sign. These are not grid rows: arity≥2 only,
unshifted degree, no incidence extension, and no equations or axioms. -/
abbrev OriginalOrdinaryHigher21 (H : Incidence A O) (g : A → ℤ)
    (C : Category.{0,0,1} k) (objects : O → C.Obj) :=
  ∀ (w : List A) (i j : O), H.Path i j w → 2 ≤ w.length →
    cell C objects i j (cosOrdinaryTaylorDegree21 g w)

variable (r : ∀ (i j : O) (n : ℤ), (zeroCode k (labels H g i j)).X n →ₗ[k]
  cycles (C.dg.hom (objects j) (objects i)) n)
  (T : OriginalOrdinaryHigher21 H g C objects)

/-- COS (1.1) for degree 1-r gives only the tensor-of-shifts sign.
On a singleton the actual ρ¹ is used definitionally. -/
def actualOrdinaryCOSRows21 : HomRows H g C objects
  | [], _, _, _, ne => (ne rfl).elim
  | [a], i, j, p, _ =>
    ((r i j (degree g [a]+1))
      (firstAtomAt21 (homOfSingleton21 a p) (degree g [a]+1) (by
        change g a = degree g [a] + 1 - 1
        simp [degree]))).val
  | a :: b :: w, i, j, p, _ =>
    koszulSign k (cosDesuspGamma21 g (a :: b :: w)) •
      retagCell21 (C:=C) (objects:=objects) (i:=i) (j:=j)
          (ordinaryDegree21 g (a :: b :: w)) (T (a :: b :: w) i j p (by simp))

/-- The exact Grid.put term for the ordinary higher path, in the actual target. -/
theorem actualOrdinaryCOS_encodeHigher21 (D : Grid C objects) {i j : O}
    (a b : A) (w : List A) (p : H.Path i j (a :: b :: w)) :
    encode D (actualOrdinaryCOSRows21 r T) (a :: b :: w) =
      D.put i j (degree g (a :: b :: w)+1)
        (koszulSign k (cosDesuspGamma21 g (a :: b :: w)) •
          retagCell21 (C:=C) (objects:=objects) (i:=i) (j:=j)
          (ordinaryDegree21 g (a :: b :: w)) (T _ i j p (by simp))) :=
  encode_on D (actualOrdinaryCOSRows21 r T) p (by simp)

/-- This is precisely the higher-unit part of the strictly unital ordinary
functor (COS Def. 1.12), without requiring any choice of grid basis for it. -/
theorem actualOrdinaryCOS_higherUnit21 {u : O → A}
    (zeroHigher : ∀ (w : List A) (i j : O) (p : H.Path i j w) (len : 2 ≤ w.length),
      (∃ x, u x ∈ w) → T w i j p len = 0)
    (w : List A) (i j : O) (p : H.Path i j w) (ne : w ≠ [])
    (hit : ∃ x, u x ∈ w) (hn : w.length ≠ 1) :
    actualOrdinaryCOSRows21 r T w i j p ne = 0 := by
  cases w with
  | nil => exact (ne rfl).elim
  | cons a w =>
    cases w with
    | nil => exact (hn rfl).elim
    | cons b w =>
      change koszulSign k _ • retagCell21 (C:=C) (objects:=objects) (i:=i) (j:=j) _ (T _ i j p _) = 0
      rw [zeroHigher _ i j p _ hit,retagZero21,smul_zero]

private theorem first_read_atom21 (D : Grid C objects) (i j : O)
    (n : ℤ) (a : HomLabel H i j) (ha : labels H g i j a = n-1) :
    firstMap D (actualOrdinaryCOSRows21 r T) i j n (firstAtomAt21 (k:=k) (g:=g) a n ha) =
      (r i j n (firstAtomAt21 (k:=k) (g:=g) a n ha)).val := by
  have hh : n = degree g [a.val]+1 := by
    change g a.val = n-1 at ha
    calc
      n = g a.val + 1 := by omega
      _ = degree g [a.val] + 1 := by simp [degree]
  subst n
  have p : H.Path i j [a.val] := .cons a.property.1 a.property.2 (.nil j)
  change D.read i j _ (unary (encode D (actualOrdinaryCOSRows21 r T))
    (mixed H i j (Finsupp.single a 1))) = _
  rw [mixed,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,unary_single,
    encode_on D _ p (by simp)]
  exact D.read_put i j _ _

/-- The seven-field adapter's rho1_read for ALL original inputs follows
from the already proven original fixed-Hom basis; it is not a premise. -/
theorem actualOrdinaryCOS_rho1_read21 (D : Grid C objects) (i j : O) (n : ℤ)
    (v : (zeroCode k (labels H g i j)).X n) :
    unary (encode D (actualOrdinaryCOSRows21 r T)) (mixed H i j v.val) =
      D.put i j n ((r i j n v).val) := by
  let e := originalCOSHomCoordinates21 k H g i j n
  let L := firstMap D (actualOrdinaryCOSRows21 r T) i j n
  let R := (cycles (C.dg.hom (objects j) (objects i)) n).subtype.comp (r i j n)
  have all : L.comp e.symm.toLinearMap = R.comp e.symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro a c
    have h1 : e.symm (Finsupp.single a (1:k)) = firstAtomAt21 (k:=k) (g:=g) a.val n a.property := by
      apply Subtype.ext
      exact Finsupp.supportedEquivFinsupp_symm_single (R:=k)
        {b : HomLabel H i j | labels H g i j b=n-1} a (1:k)
    have hmap : (L.comp e.symm.toLinearMap) (Finsupp.single a (1:k)) =
        (R.comp e.symm.toLinearMap) (Finsupp.single a (1:k)) := by
      change L (e.symm _) = R (e.symm _)
      rw [h1]
      exact first_read_atom21 r T D i j n a.val a.property
    have hs : Finsupp.single a c = c • Finsupp.single a (1:k) := by
      simp
    rw [hs]
    simpa only [map_smul] using congrArg (fun x => c • x) hmap
  have hv := LinearMap.congr_fun all (e v)
  change L (e.symm (e v)) = R (e.symm (e v)) at hv
  rw [LinearEquiv.symm_apply_apply] at hv
  exact (first_put D _ i j n v).trans (congrArg (D.put i j n) hv)

#print axioms actualOrdinaryCOS_encodeHigher21
#print axioms actualOrdinaryCOS_higherUnit21
#print axioms actualOrdinaryCOS_rho1_read21

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end