import Mathlib.CategoryTheory.Iso

/-! Preserve one *fixed* whole mark and compare its two actual splits.
A single equality of the same whole projector supplies the forced
primitive match, without adjusting the whole or any linked residue
mark. Independence of a separately fixed primitive mark is not assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {A B X Y : C}
variable (i : A ⟶ X) (r : X ⟶ A) (j : B ⟶ Y) (q : Y ⟶ B)
    (hi : i ≫ r = 𝟙 A) (hj : j ≫ q = 𝟙 B) (e : X ≅ Y)
    (he : (r ≫ i) ≫ e.hom = e.hom ≫ (q ≫ j))

include hi he in
theorem originalFixedWholeSplit_inc31 :
    (i ≫ e.hom ≫ q) ≫ j = i ≫ e.hom := by
  calc
    _ = i ≫ e.hom ≫ (q ≫ j) := by simp only [Category.assoc]
    _ = i ≫ ((r ≫ i) ≫ e.hom) := by rw [he]
    _ = _ := by
      simp only [← Category.assoc,hi,Category.id_comp]

include hj he in
theorem originalFixedWholeSplit_ret31 :
    r ≫ (i ≫ e.hom ≫ q) = e.hom ≫ q := by
  calc
    _ = ((r ≫ i) ≫ e.hom) ≫ q := by simp only [Category.assoc]
    _ = (e.hom ≫ (q ≫ j)) ≫ q := by rw [he]
    _ = _ := by
      rw [Category.assoc,Category.assoc q j q,hj,Category.comp_id]

def originalFixedWholeSplitIso31 : A ≅ B where
  hom := i ≫ e.hom ≫ q
  inv := j ≫ e.inv ≫ r
  hom_inv_id := by
    calc
      _ = ((i ≫ e.hom ≫ q) ≫ j) ≫ (e.inv ≫ r) := by rw [Category.assoc]
      _ = (i ≫ e.hom) ≫ (e.inv ≫ r) := by rw [originalFixedWholeSplit_inc31 i r j q hi e he]
      _ = _ := by
        rw [Category.assoc,← Category.assoc e.hom e.inv r,Iso.hom_inv_id,Category.id_comp,hi]
  inv_hom_id := by
    calc
      _ = j ≫ e.inv ≫ (r ≫ (i ≫ e.hom ≫ q)) := by simp only [Category.assoc]
      _ = j ≫ e.inv ≫ e.hom ≫ q := by rw [originalFixedWholeSplit_ret31 i r j q hj e he]
      _ = _ := by
        rw [← Category.assoc e.inv e.hom q,Iso.inv_hom_id,Category.id_comp,hj]

theorem originalFixedWholeSplitIso31_inc :
    (originalFixedWholeSplitIso31 i r j q hi hj e he).hom ≫ j = i ≫ e.hom :=
  originalFixedWholeSplit_inc31 i r j q hi e he

theorem originalFixedWholeSplitIso31_ret :
    r ≫ (originalFixedWholeSplitIso31 i r j q hi hj e he).hom = e.hom ≫ q :=
  originalFixedWholeSplit_ret31 i r j q hj e he

include hj in
theorem originalFixedWholeSplitHom31_unique (u : A ⟶ B) (hu : u ≫ j = i ≫ e.hom) :
    u = i ≫ e.hom ≫ q := by
  have h := congrArg (fun v : A ⟶ Y => v ≫ q) hu
  simpa only [Category.assoc,hj,Category.comp_id] using h

include hj he in
theorem originalFixedWholeSplitRet31_of_fixedInc (u : A ⟶ B) (hu : u ≫ j = i ≫ e.hom) :
    r ≫ u = e.hom ≫ q := by
  rw [originalFixedWholeSplitHom31_unique i j q hj e u hu]
  exact originalFixedWholeSplit_ret31 i r j q hj e he

#print axioms originalFixedWholeSplitIso31
#print axioms originalFixedWholeSplitIso31_inc
#print axioms originalFixedWholeSplitIso31_ret
#print axioms originalFixedWholeSplitHom31_unique
#print axioms originalFixedWholeSplitRet31_of_fixedInc
end HigherReconstruction.PointRecovery.Morita
end
