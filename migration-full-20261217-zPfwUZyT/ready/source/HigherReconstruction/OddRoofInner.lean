import HigherReconstruction.OddRoofComplex
import HigherReconstruction.OddRoofHomotopy

/-! Instantiate the homotopy with q and q⁻¹ of the actual twisted Clifford
extension, then prove the left leg of the roof is a homotopy equivalence.
No small-model or projective-comparison hypothesis is used. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
variable (P : Palette k I)

abbrev qLetter : L k (P.S × ℤ) := letter₀ k (P.u,1)
abbrev invLetter : L k (P.S × ℤ) := letter₀ k (P.u,-1)

theorem decode_q : P.odd.repr.symm (qLetter P) = Q k I := by
  rw [qLetter,letter₀,unrepr,one_smul,P.odd_eq]
  change side (2*0+1) P.u.val = _
  rw [side_odd,show period k 0=1 from rfl,one_smul]
  rfl

theorem decode_i : P.odd.repr.symm (invLetter P) = Qi k I := by
  rw [invLetter,letter₀,unrepr,one_smul,P.odd_eq]
  change side (2*(-1)+1) P.u.val = _
  rw [side_odd]
  rfl

theorem decode_mul (x y : L k (P.S × ℤ)) :
    P.odd.repr.symm ((dg₁ P).mul x y) = P.odd.repr.symm x * P.odd.repr.symm y := by
  change P.odd.repr.symm (coordMul P.odd x y) = _
  rw [coordMul_at,LinearEquiv.symm_apply_apply]

theorem cross_q (x : L k (P.S × ℤ)) :
    (dg₁ P).mul (qLetter P) x =
      (dg₁ P).mul (θ (wt true P.g) 1 (push id chargeQ x)) (qLetter P) := by
  induction x using letter_ind with
  | zero => simp
  | add a b h j => simp only [map_add,LinearMap.add_apply,h,j]
  | smul r a h => simp only [map_smul,LinearMap.smul_apply,h]
  | basis a =>
    apply P.odd.repr.symm.injective
    rw [decode_mul,decode_mul,decode_q,Twist.theta_sign,theta_grade _ (atom_grade _ _),
      one_mul,decode_sigma,map_smul,letter₀,unrepr,one_smul,map_smul,smul_mul_assoc]
    exact transport (P.odd_degree a)

def innerUnit : Twist.UnitTwist (dg₁ P) chargeQ where
  q := qLetter P
  inverse := invLetter P
  zero := rfl
  degree := by
    have h := atom_grade (k:=k) (wt true P.g) (P.u,1)
    rw [show wt true P.g (P.u,1) = 0 by simp [wt,step,P.unit_grade]] at h
    exact h
  invDegree := by
    have h := atom_grade (k:=k) (wt true P.g) (P.u,-1)
    rw [show wt true P.g (P.u,-1) = -2 by simp [wt,step,P.unit_grade]] at h
    exact h
  fixed := by rw [dg₁_m]; exact mu_fixed P
  cross := cross_q P
  cancel₁ x := by
    apply P.odd.repr.symm.injective
    rw [decode_mul,decode_mul,decode_q,decode_i,← mul_assoc,undo.2,one_mul]
  cancel₂ x := by
    apply P.odd.repr.symm.injective
    rw [decode_mul,decode_mul,decode_q,decode_i,← mul_assoc,undo.1,one_mul]

/-- A contraction of id minus the Reynolds projector. -/
def K : Module.End k (Taylor.Co k (P.S × ℤ)) := (2:k)⁻¹ • (innerUnit P).H

theorem K_mem {p : ℤ} {f : Taylor.Co k (P.S × ℤ)} (hf : f ∈ oddC P p) :
    K P f ∈ oddC P (p-1) :=
  (oddC P (p-1)).smul_mem _ ((innerUnit P).H_mem hf)

theorem K_equation {p : ℤ} {f : Taylor.Co k (P.S × ℤ)} (hf : f ∈ oddC P p) :
    δ (dg₁ P) (p-1) (K P f) + K P (δ (dg₁ P) p f) = f - avg f := by
  have h : δ (dg₁ P) (p-1) ((innerUnit P).H f) + (innerUnit P).H (δ (dg₁ P) p f)
      = f - conjugate f := by
    funext w
    exact (innerUnit P).homotopy hf.2 w
  rw [K,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,← smul_add,h,avg_eval,
    smul_sub,smul_add]
  have he : (2:k)⁻¹ • f + (2:k)⁻¹ • f = f := by
    rw [← smul_add,← two_smul k f,inv_smul_smul₀ (by norm_num : (2:k) ≠ 0)]
  calc
    _ = ((2:k)⁻¹ • f + (2:k)⁻¹ • f) - ((2:k)⁻¹ • f + (2:k)⁻¹ • conjugate f) := by abel
    _ = _ := by rw [he]

theorem fixed_representative {p : ℤ} {f : Taylor.Co k (P.S × ℤ)}
    (hf : f ∈ oddC P p) (hz : δ (dg₁ P) p f = 0) :
    avg f ∈ plusC P p ∧ δ (dg₁ P) p (avg f) = 0 ∧
    K P f ∈ oddC P (p-1) ∧ δ (dg₁ P) (p-1) (K P f) = f - avg f := by
  refine ⟨(reynolds P p ⟨f,hf⟩).property,?_,K_mem P hf,?_⟩
  · rw [← avg_δ,hz,map_zero]
  · simpa only [hz,map_zero,add_zero] using K_equation P hf

theorem fixed_primitive {p : ℤ} {f : Taylor.Co k (P.S × ℤ)}
    (hf : f ∈ plusC P p) {t : Taylor.Co k (P.S × ℤ)} (ht : t ∈ oddC P (p-1))
    (he : δ (dg₁ P) (p-1) t = f) :
    avg t ∈ plusC P (p-1) ∧ δ (dg₁ P) (p-1) (avg t) = f := by
  refine ⟨(reynolds P _ ⟨t,ht⟩).property,?_⟩
  rw [← avg_δ,he,avg_of_fixed (mem_fixed.mp hf.2)]

theorem anti_exact {p : ℤ} {f : Taylor.Co k (P.S × ℤ)}
    (hf : f ∈ oddC P p) (hz : δ (dg₁ P) p f = 0) (ha : conjugate f = -f) :
    K P f ∈ oddC P (p-1) ∧ δ (dg₁ P) (p-1) (K P f) = f := by
  have h := (fixed_representative P hf hz).2.2
  rwa [avg_eval,ha,add_neg_cancel,smul_zero,sub_zero] at h

#print axioms decode_q
#print axioms decode_i
#print axioms cross_q
#print axioms innerUnit
#print axioms K_equation
#print axioms fixed_representative
#print axioms fixed_primitive
#print axioms anti_exact
end Taylor
end HigherReconstruction.OddRoof
