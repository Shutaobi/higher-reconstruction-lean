import HigherReconstruction.OddRoofDR

/-! Degree-one MC curvature iff square zero of the whole insertion
operator, with signs and the factor two shown. This bridge does not
assume normalized higher terms or square-zero graph weights. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic
variable {k A : Type*} [Field k] {g : A → ℤ} {p : ℤ}
set_option maxHeartbeats 900000

variable {m b f : Co k A}

theorem pack_uncurved (g : A → ℤ) (hm : m [] = 0) :
    pack g 1 m = insertionBar g m := by
  have h : Relative LinearMap.id (signOp g 1) (insertionBar g m) := by
    rw [signOp,show (fun a => 1 * g a) = g by funext a; rw [one_mul]]
    exact insertion_odd g m
  have r : Characteristic.read (insertionBar g m) = m := by
    funext w
    change (corestrict.comp (insertionBar g m)) (word w) = _
    rw [BarNormalizedDefect.corestrict_insertion,taylor_word]
    cases w with
    | nil => exact hm.symm
    | cons => rfl
  apply Relative.ext (pack_relative _ _ _) h rfl (signOp_one _ _)
  apply ext_word
  intro w
  exact congrFun ((pack_read g 1 m).trans r.symm) w

theorem one_symmetric (g : A → ℤ) (f b : Co k A) :
    bracket g 1 1 f b = bracket g 1 1 b f := by
  rw [skew,one_mul,sign_one,neg_one_smul,neg_neg]

theorem base_square (D : RawDG k g) : bracket g 1 1 D.m D.m = 0 := by
  rw [← read_bracket,← D.b_read,D.form.read_pack,Characteristic.comm]
  have h : D.b.comp D.b = 0 := D.bar.square
  rw [h,smul_zero,sub_zero]
  exact map_zero (readL (k:=k) (A:=A))

theorem expanded (D : RawDG k g) (f : Co k A) :
    bracket g 1 1 (D.m+f) (D.m+f) = (2:k) • δ D 1 f + bracket g 1 1 f f := by
  rw [← bracketL_eval]
  simp only [map_add,LinearMap.add_apply,bracketL_eval]
  rw [base_square,zero_add,one_symmetric g f D.m,δ_eval,differential,two_smul,add_assoc]

variable [CharZero k]

theorem bracket_zero_iff (hm : m [] = 0) (gm : ArrayGraded g 1 m) :
    bracket g 1 1 m m = 0 ↔ (insertionBar g m).comp (insertionBar g m) = 0 := by
  constructor
  · intro h
    have e := pack_bracket gm gm
    rw [h,pack_uncurved g hm] at e
    change packL g (1+1) 0 = Characteristic.comm 1 1 (insertionBar g m) (insertionBar g m) at e
    rw [map_zero,Characteristic.comm,one_mul,sign_one,AlgebraBar.op_neg_smul,one_smul,sub_neg_eq_add,
      ← two_smul k,eq_comm,smul_eq_zero] at e
    exact e.resolve_left two_ne_zero
  · intro h
    rw [← read_bracket,pack_uncurved g hm,Characteristic.comm,h,smul_zero,sub_zero]
    exact map_zero (readL (k:=k) (A:=A))

theorem corrected_square (D : RawDG k g) (hm : m [] = 0) (gm : ArrayGraded g 1 m) :
    δ D 1 (m-D.m) + (2:k)⁻¹ • bracket g 1 1 (m-D.m) (m-D.m) = 0 ↔
      (insertionBar g m).comp (insertionBar g m) = 0 := by
  have e := expanded D (m-D.m)
  rw [add_sub_cancel] at e
  rw [← bracket_zero_iff hm gm,e]
  have z (x : Co k A) : (2:k) • x = 0 ↔ x = 0 :=
    smul_eq_zero.trans (or_iff_right two_ne_zero)
  rw [← z (_ + (2:k)⁻¹ • _),smul_add,smul_inv_smul₀ two_ne_zero]

#print axioms pack_uncurved
#print axioms base_square
#print axioms expanded
#print axioms bracket_zero_iff
#print axioms corrected_square
end HigherReconstruction.OddRoof.Taylor
