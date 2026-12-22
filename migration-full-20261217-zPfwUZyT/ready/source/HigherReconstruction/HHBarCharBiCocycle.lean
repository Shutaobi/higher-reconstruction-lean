import HigherReconstruction.HHBarCharBiCup

/-!
Expand [b,z]=0 into the two outer faces and the insertion differential.
The proof holds for arbitrary integral degrees and all arities at once.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


variable {D : RawDG k g}
variable (z : D.bar.cycles p)

def symbol : Co k A := corestrict.comp z.val

theorem charge (g : A → ℤ) (p : ℤ) :
    ((θ (k:=k) g 1).comp corestrict).comp (signOp g p) =
      koszulSign k p • ((θ g (p+1)).comp corestrict) := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    signOp_word,map_smul,map_smul,corestrict_word]
  cases w with
  | nil => simp
  | cons i w =>
    cases w with
    | cons j w => simp
    | nil =>
      change koszulSign k (p*degree g [i]) • θ g 1 (letter₀ k i) =
        koszulSign k p • θ g (p+1) (letter₀ k i)
      rw [theta_grade _ (atom_grade g i),theta_grade _ (atom_grade g i),
        smul_smul,smul_smul,← koszulSign_add,← koszulSign_add,show degree g [i]=g i by simp [degree],
        show p+(p+1)*(g i+1) = (p+p)+(p*g i+1*(g i+1)) by ring,
        koszulSign_add (p+p),koszulSign_add p p,sign_square,one_mul,one_mul]

theorem symbol_grade {v : V k A} (hv : v ∈ Homogeneous k g q) :
    Grade g (q+p) (symbol z v) :=
  from_word ((show Form g p z.val from z.property.1).grade hv)

theorem symbol_sign (w : V k A) :
    θ g 1 (symbol z w) = koszulSign k (p+1) • symbol z (parity g w) := by
  induction w using word_ind with
  | zero => simp
  | add u v h j => simp only [map_add,h,j,smul_add]
  | smul r w h => rw [map_smul,map_smul,h,map_smul,map_smul,smul_comm]
  | basis w =>
    rw [theta_grade _ (symbol_grade z (word_grade g w)),one_mul,parity_word,map_smul,
      smul_smul,← koszulSign_add,show degree g w+p+1 = p+1+degree g w by omega]

theorem symbol_chain (w : V k A) :
    D.project (z.val w) = koszulSign k p • symbol z (D.b w) := by
  have h : D.bar.diff p z.val = 0 := z.property.2
  rw [AlgebraBar.diff_eq,sub_eq_zero] at h
  have e := LinearMap.congr_fun h w
  rw [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.comp_apply] at e
  change corestrict (D.bar.b (z.val w)) = koszulSign k p • corestrict (z.val (D.bar.b w))
  rw [e,map_smul]

theorem two_faces (w : V k A) :
    D.d (symbol z w) =
      koszulSign k (p+1) • symbol z (D.b w) +
      koszulSign k (p+1) • conv D ((θ g (p+1)).comp corestrict) (symbol z) w -
      conv D ((θ g 1).comp (symbol z)) corestrict w := by
  have e := symbol_chain z w
  rw [project_formula,conv_relative _ (show Form g p z.val from z.property.1),
    charge,conv_scale,LinearMap.smul_apply] at e
  change -D.d (symbol z w) - (conv D ((θ g 1).comp (symbol z)) corestrict w +
    koszulSign k p • conv D ((θ g (p+1)).comp corestrict) (symbol z) w) = _ at e
  rw [← neg_sign,neg_smul,neg_smul,← e]
  abel

#print axioms two_faces
#print axioms symbol_sign
end HigherReconstruction.Characteristic.DiagonalBar
