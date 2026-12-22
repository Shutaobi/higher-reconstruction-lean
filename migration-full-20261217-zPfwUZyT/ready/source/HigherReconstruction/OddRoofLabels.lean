import HigherReconstruction.OddRoofFrames

/-! Exact monomial support of multiplication, parity transport, and the
transformed letters. No boundedness in the Laurent exponent is needed. -/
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
namespace Prism
open Characteristic
open scoped TensorProduct
variable (P : Palette k I)

variable {T : Type*}

def adjusted (i j : Bool) (a : T × ℤ) : T × ℤ := (a.1,bit i+a.2-bit j)
def moveLabel (i : Bool) (a : T × ℤ) : T × ℤ := adjusted i (first i a) a

theorem move_even (i : Bool) (a : T × ℤ) : ∃ m, (moveLabel i a).2 = 2*m := by
  use (bit i+a.2)/2
  simp only [moveLabel,adjusted,first,bit_next]
  omega

theorem move_twice (i : Bool) (a : T × ℤ) : moveLabel i (Taylor.twice a) = Taylor.twice a := by
  simp only [moveLabel,adjusted,first,Taylor.twice,turn_even]
  exact Prod.ext rfl (by dsimp only; omega)

abbrev atom (a : E P) : A P := letter₀ k a
abbrev basis (a : E P) : W P := letter (atom P a)

omit [CharZero k] in
theorem basis_eq (a : E P) : basis P a = word [a] := by
  rw [basis,atom,letter₀,letter_single,one_smul]

omit [CharZero k] in
theorem basis_cons (a : E P) (w : List (E P)) :
    word (k:=k) (a::w) = basis P a * word w := by
  rw [basis_eq,← word_append]; rfl

theorem product (a b : E P) :
    (d P).mul (atom P a) (atom P b) =
      koszulSign k (a.2*(P.g b.1+1)) •
        Unfold.shift (a.2+b.2) (Unfold.double (P.basic.repr (a.1.val*b.1.val))) := by
  change coordMul P.odd (Finsupp.single a 1) (Finsupp.single b 1) = _
  rw [coordMul_basis,P.odd_eq,P.odd_eq,side_mul _ _ _ _ _ (P.repr_sign b.1),
    map_smul,P.odd_translate]

theorem product_support {a b c : E P} (h : c ∈ ((d P).mul (atom P a) (atom P b)).support) :
    c.2 = a.2+b.2 ∧ P.size c.1 = P.size a.1 + P.size b.1 := by
  classical
  rw [product] at h
  have j := Finsupp.support_smul h
  rw [Unfold.shift,Finsupp.lmapDomain_apply] at j
  obtain ⟨⟨z,p⟩,hz,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support j)
  rw [Unfold.double,Finsupp.lmapDomain_apply] at hz
  obtain ⟨⟨t,m⟩,ht,htz⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj htz
  have he : m = 0 := P.product_zero a.1 b.1 (t,m) ht
  exact ⟨by dsimp only; omega,P.product_order a.1 b.1 (t,m) ht⟩

theorem step_product (i : Bool) {a b c : E P}
    (h : c ∈ ((d P).mul (atom P a) (atom P b)).support) :
    first i c = first (first i a) b := by
  rw [first,(product_support P h).1,turn_add]
  rfl

theorem decode_atom (a : E P) : P.odd.repr.symm (atom P a) = side a.2 a.1.val := by
  rw [atom,letter₀,unrepr,one_smul,P.odd_eq]

theorem decode_q (i : Bool) : P.odd.repr.symm (q P i) = side (bit i) (1 : Exterior k I) :=
  decode_atom P (P.u,bit i)

theorem decode_qi (i : Bool) : P.odd.repr.symm (qi P i) = side (-bit i) (1 : Exterior k I) :=
  decode_atom P (P.u,-bit i)

def sx (i : Bool) (a : E P) : k :=
  koszulSign k (bit i) * koszulSign k (bit i*(P.g a.1+1))

def sy (i j : Bool) (a : E P) : k :=
  -(koszulSign k (gr P (adjusted i j a)+1) * sx P i a)

theorem X_atom (i j : Bool) (a : E P) :
    X P i j (atom P a) = sx P i a • atom P (adjusted i j a) := by
  apply P.odd.repr.symm.injective
  rw [X_eq,map_smul,map_smul,decode_mul,decode_mul,decode_q,decode_atom,decode_qi,
    decode_atom,side_mul _ _ _ _ _ (P.repr_sign a.1),one_mul,smul_mul_assoc,
    side_mul _ _ 0 _ _ (by rw [map_one,sign_zero,one_smul]),mul_zero,sign_zero,one_smul,
    mul_one,sx,mul_smul]
  rfl

theorem Y_atom (i j : Bool) (a : E P) :
    Y P i j (atom P a) = sy P i j a • atom P (adjusted i j a) := by
  rw [Y_eq,X_atom,map_smul,atom,theta_grade _ (atom_grade (gr P) _),one_mul,sy,neg_smul,
    mul_smul,smul_comm]

omit [CharZero k] in
theorem adjusted_grade (i j : Bool) (a : E P) :
    gr P (adjusted i j a) = gr P a + bit i - bit j := by
  simp only [gr,wt,step,one_mul,adjusted]
  omega

theorem Y_even_left (a : E P) :
    Y P false false (atom P a) = koszulSign k (gr P a) • atom P a := by
  rw [Y_eq,X_eq]
  change -(θ (gr P) 1 (koszulSign k 0 • (dg₁ P).mul
    ((dg₁ P).mul (letter₀ k (P.u,0)) _) (letter₀ k (P.u,0)))) = _
  rw [sign_zero,one_smul,(odd_unit P).left,(odd_unit P).right,atom,
    theta_grade _ (atom_grade (gr P) _),one_mul,← neg_sign,neg_smul,neg_neg]

theorem Y_even_right (a : E P) : Y P true true (atom P (Taylor.twice a)) = atom P (Taylor.twice a) := by
  have h : adjusted true true (Taylor.twice a) = Taylor.twice a := by
    simp only [adjusted,Taylor.twice]
    exact Prod.ext rfl (by dsimp only; omega)
  rw [Y_atom,h,sy,h,sx]
  have r : gr P (Taylor.twice a)+1 = (P.g a.1+1)+2*a.2 := by
    simp only [gr,wt,step,Taylor.twice,one_mul]
    omega
  rw [r,sign_even,show bit true = 1 from rfl,one_mul,sign_one,neg_one_mul,mul_neg,
    show (Taylor.twice a).1 = a.1 from rfl,sign_square,neg_neg,one_smul]

#print axioms product_support
#print axioms step_product
#print axioms X_atom
#print axioms Y_atom
#print axioms Y_even_left
#print axioms Y_even_right
end Prism
end Taylor
end HigherReconstruction.OddRoof
