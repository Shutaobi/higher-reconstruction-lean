import HigherReconstruction.HHBCReversePhase
import HigherReconstruction.HHBarCharHExtUnaryConjugate
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open COS HHBarMap.DGSide
open BarTriangular BarCoderivation BarVariation BarMarked HHBarMap
open scoped Classical
universe u
set_option maxHeartbeats 1700000
variable {k : Type u} [Field k] {X : Live k}
namespace Coordinates
variable (P : Coordinates X)
open HigherReconstruction.Characteristic.K.HExt.Unary

def phaseLin : Letters k P.I →ₗ[k] Letters k P.I :=
  Finsupp.linearCombination k (fun a => koszulSign k (P.deg a) • Finsupp.single a 1)

theorem phaseLin_single (a : P.I) (c : k) :
    P.phaseLin (Finsupp.single a c) = (c * koszulSign k (P.deg a)) • Finsupp.single a 1 := by
  rw [phaseLin,Finsupp.linearCombination_single,smul_smul]

theorem phaseLin_coeff (x : Letters k P.I) (a : P.I) :
    P.phaseLin x a = koszulSign k (P.deg a) * x a := by
  classical
  have e : (Finsupp.lapply a).comp P.phaseLin =
      koszulSign k (P.deg a) • (Finsupp.lapply a : Letters k P.I →ₗ[k] k) := by
    apply Finsupp.lhom_ext
    intro j c
    rw [LinearMap.comp_apply,P.phaseLin_single]
    change ((c * koszulSign k (P.deg j)) • Finsupp.single j (1:k)) a =
      koszulSign k (P.deg a) * Finsupp.single j c a
    by_cases h : a = j
    · subst a; simp [mul_comm]
    · simp [h]
  exact LinearMap.congr_fun e x

theorem phaseLin_grade (n : ℤ) (x : X.val.T) (hx : x ∈ X.val.W n) :
    P.phaseLin (P.r.symm x) = P.r.symm (koszulSign k n • x) := by
  apply Finsupp.ext
  intro a
  rw [P.phaseLin_coeff,map_smul]
  change koszulSign k (P.deg a) * P.b.repr x a = koszulSign k n * P.b.repr x a
  by_cases h : P.b.repr x a = 0
  · simp [h]
  · rw [P.coeff n x hx a (Finsupp.mem_support_iff.mpr h)]

private theorem phase_sqr (n : ℤ) : koszulSign k n * koszulSign k n = 1 := by unfold koszulSign; split <;> simp

def phaseIso : Letters k P.I ≃ₗ[k] Letters k P.I where
  toLinearMap := P.phaseLin
  invFun := P.phaseLin
  left_inv x := by
    apply Finsupp.ext; intro a
    change P.phaseLin (P.phaseLin x) a = x a
    rw [P.phaseLin_coeff,P.phaseLin_coeff,← mul_assoc,phase_sqr,one_mul]
  right_inv x := by
    apply Finsupp.ext; intro a
    change P.phaseLin (P.phaseLin x) a = x a
    rw [P.phaseLin_coeff,P.phaseLin_coeff,← mul_assoc,phase_sqr,one_mul]

def phaseArrow := HigherReconstruction.Characteristic.K.HExt.Unary.Taylor.strict P.phaseLin

theorem phase_graded : Graded P.w P.w P.phaseArrow := by
  apply Taylor.strict_graded
  intro i j h
  by_contra ne
  have e : j ≠ i := fun p => ne (congrArg P.w p)
  rw [P.phaseLin_single] at h
  exact (Finsupp.mem_support_iff.mp h) (by simp [e])

theorem phase_strict : Strict P.u P.u P.phaseArrow := by
  constructor
  · simp [phaseArrow,HigherReconstruction.Characteristic.K.HExt.Unary.Taylor.strict,corestrict_word,P.phaseLin_single,P.degree_unit,koszulSign]
  · intro w _ hw
    cases w with
    | nil => simp at hw
    | cons a w =>
      cases w with
      | nil => simp at hw
      | cons b w => simp [phaseArrow,HigherReconstruction.Characteristic.K.HExt.Unary.Taylor.strict,corestrict_word]

def plus : List P.I → Letters k P.I := Taylor.transfer P.phaseIso P.raw

theorem phase_chain :
    (expand P.phaseArrow).comp (insertionBar P.w P.plus) =
      P.differential.comp (expand P.phaseArrow) := by
  rw [phaseArrow,Taylor.diagonal_expand]
  symm
  exact Taylor.transfer_commute P.phaseIso P.raw (by
    intro i j h
    simpa [degree] using P.phase_graded [i] (by simp) j (by simpa [phaseArrow,HigherReconstruction.Characteristic.K.HExt.Unary.Taylor.strict,corestrict_word] using h))

theorem phase_unary : unary P.phaseArrow = P.phaseLin := by
  apply Finsupp.lhom_ext
  intro a r
  rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by simp,
    map_smul,map_smul,unary_single]
  simp [phaseArrow,HigherReconstruction.Characteristic.K.HExt.Unary.Taylor.strict,corestrict_word]

theorem phase_word (w : List P.I) :
    diagonal P.phaseLin (word w) = koszulSign k (degree P.deg w) • word w := by
  induction w with
  | nil => simp [degree,word_nil,koszulSign]
  | cons a w ih =>
    have e : diagonal P.phaseLin (word [a]) = koszulSign k (P.deg a) • word [a] := by
      simp only [diagonal_word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        P.phaseLin_single,one_mul,map_smul,letter_single,one_smul]
    rw [show word (k:=k) (a::w) = word [a] * word w from word_append [a] w,
      map_mul,e,ih,smul_mul_assoc,mul_smul_comm,smul_smul,← koszulSign_add,← word_append]
    rfl

theorem plus_cons (a : P.I) (w : List P.I) :
    P.plus (a::w) = koszulSign k (degree P.deg (a::w)) • P.phaseLin (P.raw (a::w)) := by
  unfold plus Taylor.transfer
  change P.phaseIso.symm (taylor P.raw (diagonal P.phaseLin (word (a::w)))) = _
  rw [P.phase_word,map_smul,map_smul,taylor_word]
  rfl

theorem plus_one (a : P.I) :
    P.plus [a] = P.r.symm (X.val.d (P.b a)) := by
  rw [P.plus_cons,raw]
  change _ • P.phaseLin (-(P.r.symm (X.val.d (P.b a)))) = _
  rw [map_neg,P.phaseLin_grade (P.deg a+1) _ (X.val.valid.shift (P.wt a)),map_smul,
    smul_neg,smul_smul]
  have e : degree P.deg [a] = P.deg a := by simp [degree]
  rw [e,koszulSign_add,← mul_assoc,phase_sqr,one_mul,
    show koszulSign k 1 = -1 by simp [koszulSign],neg_one_smul,neg_neg]

theorem plus_two (a b : P.I) : P.plus [a,b] = P.raw [a,b] := by
  rw [P.plus_cons,raw]
  change _ • P.phaseLin (koszulSign k (P.w a) • P.r.symm (P.b a * P.b b)) = _
  rw [map_smul,P.phaseLin_grade (P.deg a+P.deg b) _ (X.val.valid.product (P.wt a) (P.wt b)),
    map_smul,smul_comm (koszulSign k (degree P.deg [a,b])),smul_smul]
  have e : degree P.deg [a,b] = P.deg a + P.deg b := by simp [degree]
  rw [e,smul_smul,mul_assoc,phase_sqr,mul_one]
  rfl

theorem plus_nil : P.plus [] = 0 := by
  unfold plus Taylor.transfer
  rw [word_nil,map_one,← word_nil,taylor_word,map_zero]

theorem plus_long (a b c : P.I) (w : List P.I) : P.plus (a::b::c::w) = 0 := by
  rw [P.plus_cons,P.raw_long,map_zero,smul_zero]

theorem reverse_read_native (R : Frame X)
    (q : Letters k P.I →ₗ[k] Letters k R.I)
    (read : ∀ n (z : Cy X n), q (P.r.symm z.val) =
      R.mark.symm (DFinsupp.single n ((At.boundaries X.val.W X.val.d n).mkQ z)))
    (n : ℤ) (z : Cy X n) :
    (q.comp P.phaseLin) (P.r.symm z.val) =
      R.mark.symm (DFinsupp.single n
        ((phase (k:=k) (H X.val n) n).symm ((At.boundaries X.val.W X.val.d n).mkQ z))) :=
  reverse_phase P R q P.phaseLin (fun n z => P.phaseLin_grade n z.val z.property.1) read n z

#print axioms phaseLin_grade
#print axioms phase_chain
#print axioms phase_strict
#print axioms plus_one
#print axioms plus_two
#print axioms plus_nil
#print axioms plus_long
#print axioms reverse_read_native
end Coordinates
end HigherReconstruction.HHPrimitive.Anchor.Local
end
