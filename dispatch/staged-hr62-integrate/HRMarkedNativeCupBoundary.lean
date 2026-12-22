import HigherReconstruction.HRMarkedNativeCupLeibniz

/-! Existing exacts for the same RawDG form a two-sided cup ideal
when the other factor is closed. The witness is the actual cup of
one given primitive and the other closed cochain. No HH operations
are axiomatized here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.NativeCup
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension
open Ordered
variable {k A : Type*} [Field k] {g : A → ℤ} (D : RawDG k g)
variable {p q : ℤ} {f h : Co k A}

theorem audit_cup_exact_left (ef : f ∈ exacts D p) (hh : Weight g q h)
    (ch : defect D q h = 0) : auditTensorCup D (q+1) f h ∈ exacts D (p+q+1) := by
  obtain ⟨z,hz,rfl⟩ := is_exact.mp ef
  let u : Co k A := corestrict.comp z
  have hu : Weight g (p-1) u := hz.read_grade
  have H := defect_exact (D:=D) (audit_tensor_cup_weight D hu hh)
  rw [audit_ordered_defect_cup D hu hh,defect_symbol D hz,ch] at H
  simpa only [auditTensorCup,conv_zero_right,smul_zero,add_zero,
    show p-1+q+1+1=p+q+1 by omega] using H

theorem audit_cup_exact_right (hf : Weight g p f) (cf : defect D p f = 0)
    (eh : h ∈ exacts D q) : auditTensorCup D (q+1) f h ∈ exacts D (p+q+1) := by
  obtain ⟨z,hz,rfl⟩ := is_exact.mp eh
  let u : Co k A := corestrict.comp z
  have hu : Weight g (q-1) u := hz.read_grade
  have H := defect_exact (D:=D) (audit_tensor_cup_weight D hf hu)
  rw [audit_ordered_defect_cup D hf hu,cf,defect_symbol D hz] at H
  simp only [auditTensorCup,LinearMap.zero_comp,conv_zero_left,zero_add,
    show q-1+1+1=q+1 by omega,show p+(q-1)+1+1=p+q+1 by omega] at H
  have H' := (exacts D (p+q+1)).smul_mem (koszulSign k (p+1)) H
  rwa [smul_smul,sign_square,one_smul] at H'

private theorem tensorCup_sub_both (s : ℤ) (f f' h h' : Co k A) :
    auditTensorCup D s f h - auditTensorCup D s f' h' =
      auditTensorCup D s (f-f') h + auditTensorCup D s f' (h-h') := by
  change HHBarMap.conv D.mul (f.comp (signOp g s)) h -
      HHBarMap.conv D.mul (f'.comp (signOp g s)) h' =
    HHBarMap.conv D.mul ((f-f').comp (signOp g s)) h +
      HHBarMap.conv D.mul (f'.comp (signOp g s)) (h-h')
  rw [LinearMap.sub_comp,HHBarMap.conv_sub₁,HHBarMap.conv_sub₂]
  abel

theorem audit_cup_exact_difference {f' h' : Co k A}
    (ef : f-f' ∈ exacts D p) (eh : h-h' ∈ exacts D q)
    (hf' : Weight g p f') (cf' : defect D p f' = 0)
    (hh : Weight g q h) (ch : defect D q h = 0) :
    auditTensorCup D (q+1) f h - auditTensorCup D (q+1) f' h' ∈ exacts D (p+q+1) := by
  rw [tensorCup_sub_both]
  exact (exacts D (p+q+1)).add_mem (audit_cup_exact_left D ef hh ch)
    (audit_cup_exact_right D hf' cf' eh)

#print axioms audit_cup_exact_left
#print axioms audit_cup_exact_right
#print axioms audit_cup_exact_difference
end HigherReconstruction.Characteristic.DiagonalBar.NativeCup
end
