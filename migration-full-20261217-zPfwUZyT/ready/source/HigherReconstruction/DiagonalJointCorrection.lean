import HigherReconstruction.DiagonalJointError

/-! # Correcting both ends of a square on one remaining arity -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
namespace BarArrow
open Arity
variable {F : BarArrow X Y}
namespace Contraction
variable (L : Contraction F)
variable {n : ℕ} {a : Op k A} {b : Op k B}

def lower (p : ℤ) (a : Op k A) (b : Op k B) :=
  Arity.lift h (p-1) (L.H.comp ((F.error a b).comp L.G))

def upper (p : ℤ) (a : Op k A) (b : Op k B) :=
  Arity.lift g p (L.G.comp (F.error a b))

theorem low_fil (m : Fil n (F.error a b)) : Fil n (L.H.comp ((F.error a b).comp L.G)) := by
  intro w hw
  rw [LinearMap.comp_apply,LinearMap.comp_apply,m.kill (L.shortG (word_short w hw)),map_zero]

theorem lower_on (ha : Form g p a) (hb : Form h p b) (m : Fil n (F.error a b))
    {x : Words k A} (hx : x ∈ Short k A (n+1)) :
    L.lower p a b (F.f x) = L.H (F.error a b x) := by
  rw [lower,lift_first (L.hom_left ha hb) (L.low_fil m) (L.shortF hx)]
  · rw [LinearMap.comp_apply,LinearMap.comp_apply,L.retract]
  · rw [LinearMap.comp_apply,LinearMap.comp_apply,L.retract,L.letterH,L.error_first ha hb m hx]

theorem upper_on (ha : Form g p a) (hb : Form h p b) (m : Fil n (F.error a b))
    {x : Words k A} (hx : x ∈ Short k A (n+1)) :
    L.upper p a b x = L.G (F.error a b x) := by
  have f : Fil n (L.G.comp (F.error a b)) := by
    intro w hw
    rw [LinearMap.comp_apply,m w hw,map_zero]
  apply lift_first (L.hom_right ha hb) f hx
  rw [LinearMap.comp_apply,L.letterG,L.error_first ha hb m hx]

theorem lower_d (ha : Form g p a) (hb : Form h p b) (m : Fil n (F.error a b))
    {t : Op k A} (j : F.Joint t (Y.diff p b))
    {x : Words k A} (hx : x ∈ Short k A (n+1)) :
    Y.diff (p-1) (L.lower p a b) (F.f x) =
      F.error a b x - F.f (L.G (F.error a b x)) := by
  have hs : koszulSign k (p-1) = -koszulSign k p := by
    apply neg_eq_iff_eq_neg.mp
    rw [neg_sign,sub_add_cancel]
  rw [Y.diff_eq,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    L.lower_on ha hb m hx,F.chain,L.lower_on ha hb m (L.shortX hx),hs,neg_smul,sub_neg_eq_add,
    ← L.error_homotopy j a x,L.hom _ (L.error_first ha hb m hx)]

include L in
theorem repair_step (ha : Form g p a) (hb : Form h p b) (m : Fil n (F.error a b))
    {t : Op k A} (j : F.Joint t (Y.diff p b)) :
    ∃ (u : Op k A) (d : Op k B), Form g p u ∧ Form h (p-1) d ∧ Fil n d ∧
      Fil (n+1) (F.error (a+u) (b-Y.diff (p-1) d)) := by
  refine ⟨L.upper p a b,L.lower p a b,lift_form (L.hom_right ha hb),lift_form (L.hom_left ha hb),
    lift_fil (L.hom_left ha hb) (L.low_fil m),?_⟩
  intro w hw
  rw [error_apply,LinearMap.sub_apply,LinearMap.add_apply,
    L.lower_d ha hb m j (word_short w hw),L.upper_on ha hb m (word_short w hw),
    map_add,error_apply]
  abel

#print axioms lower_d
#print axioms repair_step
end Contraction
end BarArrow
end HigherReconstruction.Characteristic
end
