import HigherReconstruction.OddRoofPolyEvenOps
import HigherReconstruction.OddRoofPolyLeibniz
import HigherReconstruction.OddRoofPolyBound
/-! An algebraic Jacobi test for the skew of a bilinear operation.
Its associator need not be pre-Lie: the two symmetry defects suffice. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


variable {V : Type*} [AddCommGroup V] [Module k V]
  (x y z : k) (A B C : V) (p q : V → V → V → V)

def alt (x y z : k) (A B C : V) (t : V → V → V → V) :=
  t A B C - x • t B A C - z • t A C B + (z*y) • t C A B +
    (x*y) • t B C A - (x*y*z) • t C B A

theorem alt_add :
    alt x y z A B C (fun a b c => p a b c + q a b c) =
      alt x y z A B C p + alt x y z A B C q := by
  simp only [alt,smul_add]
  abel

theorem alt_right (h : p A B C = z • p A C B)
    (h' : p B A C = y • p B C A) (h'' : p C A B = x • p C B A) :
    alt x y z A B C p = 0 := by
  rw [alt,h,h',h'',smul_smul,smul_smul,show z*y*x=x*y*z by ring]
  abel

theorem alt_left (h : q A B C = x • q B A C)
    (h' : q A C B = y • q C A B) (h'' : q B C A = z • q C B A) :
    alt x y z A B C q = 0 := by
  rw [alt,h,h',h'',smul_smul,smul_smul]
  abel

def associator (h : V →ₗ[k] V →ₗ[k] V) (a b c : V) : V :=
  h (h a b) c - h a (h b c)

def skewOp (h : V →ₗ[k] V →ₗ[k] V) (x : k) (a b : V) :=
  h a b - x • h b a

theorem alt_formula (h : V →ₗ[k] V →ₗ[k] V) (hx : x*x=1) :
    skewOp h (y*z) (skewOp h x A B) C + x • skewOp h (x*z) B (skewOp h y A C) -
      skewOp h (x*y) A (skewOp h z B C) =
      alt x y z A B C (associator h) := by
  have e : x*(x*z) = z := by rw [← mul_assoc,hx,one_mul]
  have f : x*(x*z*y) = z*y := by rw [← mul_assoc,e]
  simp only [skewOp,associator,alt,map_sub,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_sub,smul_smul,e,f,
    show y*z*x=x*y*z by ring]
  rw [mul_comm y z]
  abel

#print axioms alt_add
#print axioms alt_right
#print axioms alt_left
#print axioms alt_formula
end HigherReconstruction.OddRoof.DiscChart.Weight
end

/-! Compute the two mixed second-order remnants of one contraction.
The derivative-contraction cross terms cancel before any symmetry
of the two remaining terms is used. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


variable [DecidableEq I] [Fintype I] (z : Labels I) (A B C : Poly k I)

theorem half_formula :
    halfL z A B = ∑ i, wedgeL z (dL i A) (contractL z i B) := by
  funext s
  rw [Finset.sum_apply]
  rfl

theorem nested_left :
    halfL z (halfL z A B) C =
      ∑ i, ∑ j, wedgeL z (dL j (wedgeL z (dL i A) (contractL z i B))) (contractL z j C) := by
  rw [half_formula,half_formula]
  simp only [map_sum,LinearMap.sum_apply]
  rw [Finset.sum_comm]

theorem nested_right :
    halfL z A (halfL z B C) =
      ∑ i, ∑ j, wedgeL z (dL i A) (contractL z i (wedgeL z (dL j B) (contractL z j C))) := by
  rw [half_formula,half_formula]
  simp only [map_sum]

def dx2 :=
  ∑ i, ∑ j, wedgeL z (dL j (dL i A)) (wedgeL z (contractL z i B) (contractL z j C))

def di2 :=
  ∑ i, ∑ j, wedgeL z (dL i A) (wedgeL z (dL j B) (contractL z i (contractL z j C)))

omit [Fintype I] [DecidableEq I] in
theorem negPoly (r : k) (x : Poly k I) : (-r) • x = -(r • x) := neg_smul r x

theorem split_double {b : ℤ} (hb : Colour (b+1) B) :
    halfL z (halfL z A B) C - halfL z A (halfL z B C) =
      dx2 z A B C + χ k b • di2 z A B C := by
  rw [nested_left,nested_right,dx2,di2]
  simp only [← Finset.sum_sub_distrib,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [d_wedge,contract_rule z (d_colour j hb),map_add,LinearMap.add_apply,
      wedge_assoc,wedge_assoc,d_contract,map_add,map_smul,sign_step,negPoly]
  abel

#print axioms half_formula
#print axioms nested_left
#print axioms nested_right
#print axioms split_double
end HigherReconstruction.OddRoof.DiscChart.Weight
end

/-! The two associator terms have opposite symmetry types. The
odd-slot double derivative signs include the Euler contraction. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


variable [DecidableEq I] [Fintype I] (z : Labels I)
  {A B C : Poly k I} {a b c : ℤ}

omit [Fintype I] in
theorem contraction_colour (h : Colour (a+1) A) (i : Option I) :
    Colour a (contractL z i A) := by
  simpa only [add_sub_cancel_right] using contract_colour z i h

theorem dx2_swap (A : Poly k I) (hb : Colour (b+1) B) (hc : Colour (c+1) C) :
    dx2 z A B C = χ k (b*c) • dx2 z A C B := by
  rw [dx2,dx2,Finset.sum_comm]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [d_comm j i,wedge_swap z (contraction_colour z hb i) (contraction_colour z hc j),map_smul]

theorem di2_swap (C : Poly k I) (ha : Colour (a+1) A) (hb : Colour (b+1) B) :
    di2 z A B C = -(χ k ((a+1)*(b+1)) • di2 z B A C) := by
  rw [di2,di2,Finset.sum_comm]
  simp only [Finset.smul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [← wedge_assoc,← wedge_assoc,
    wedge_swap z (d_colour i ha) (d_colour j hb),contract_anticommute z i j,
    map_neg,map_smul,LinearMap.smul_apply]

omit [Fintype I] [DecidableEq I] in
theorem second_sign (a b : ℤ) :
    -(χ k b * χ k ((a+1)*(b+1))) = χ k (a*b) * χ k a := by
  rw [← sign_sum,← sign_sum,show b + (a+1)*(b+1) = a*b+a+2*b+1 by ring,sign_step,neg_neg]
  exact sign_congr (by omega)

def defect (A B C : Poly k I) : Poly k I :=
  associator (halfL z) A B C - dx2 z A B C

theorem defect_formula (A C : Poly k I) (hb : Colour (b+1) B) :
    defect z A B C = χ k b • di2 z A B C := by
  rw [defect,associator,split_double z A B C hb,add_sub_cancel_left]

theorem defect_swap (C : Poly k I) (ha : Colour (a+1) A) (hb : Colour (b+1) B) :
    defect z A B C = χ k (a*b) • defect z B A C := by
  rw [defect_formula z A C hb,defect_formula z B C ha,di2_swap z C ha hb,
    smul_neg,smul_smul,smul_smul,← negPoly,second_sign]

#print axioms contraction_colour
#print axioms dx2_swap
#print axioms di2_swap
#print axioms second_sign
#print axioms defect_formula
#print axioms defect_swap
end HigherReconstruction.OddRoof.DiscChart.Weight
end

/-! Graded Jacobi on actual Laurent/exterior coordinates and on
the positive weight subspaces. This includes mixed Euler terms. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


variable [DecidableEq I] [Fintype I] (z : Labels I)
  {A B C : Poly k I} {a b c : ℤ}

theorem cancellation (ha : Colour (a+1) A) (hb : Colour (b+1) B) (hc : Colour (c+1) C) :
    alt (χ k (a*b)) (χ k (a*c)) (χ k (b*c)) A B C (associator (halfL z)) = 0 := by
  have e : (associator (halfL (k:=k) z)) =
      fun X Y Z => dx2 z X Y Z + defect z X Y Z := by
    funext X Y Z
    unfold defect
    abel
  rw [e,alt_add,alt_right _ _ _ _ _ _ _
      (dx2_swap z A hb hc) (dx2_swap z B ha hc) (dx2_swap z C ha hb),
    alt_left _ _ _ _ _ _ _
      (defect_swap z C ha hb) (defect_swap z B ha hc) (defect_swap z A hb hc),add_zero]

theorem jacobi_colour (ha : Colour (a+1) A) (hb : Colour (b+1) B) (hc : Colour (c+1) C) :
    br z a (b+c) A (br z b c B C) =
      br z (a+b) c (br z a b A B) C + eps k a b • br z b (a+c) B (br z a c A C) := by
  have h := alt_formula (χ k (a*b)) (χ k (a*c)) (χ k (b*c)) A B C
      (halfL z) (sign_square (a*b))
  have h₁ : χ k (a*c) * χ k (b*c) = χ k ((a+b)*c) := by rw [add_mul,sign_sum]
  have h₂ : χ k (a*b) * χ k (b*c) = χ k (b*(a+c)) := by rw [mul_add,sign_sum,mul_comm b a]
  have h₃ : χ k (a*b) * χ k (a*c) = χ k (a*(b+c)) := by rw [mul_add,sign_sum]
  rw [cancellation z ha hb hc,h₁,h₂,h₃] at h
  exact (sub_eq_zero.mp h).symm

theorem jacobi (ha : Grade a A) (hb : Grade b B) (hc : Grade c C) :
    br z a (b+c) A (br z b c B C) =
      br z (a+b) c (br z a b A B) C + eps k a b • br z b (a+c) B (br z a c A C) :=
  jacobi_colour z ha.colour hb.colour hc.colour

theorem jacobi_weighted {W : ℕ} {r s t : ℤ}
    (ha : A ∈ space k I W a r) (hb : B ∈ space k I W b s) (hc : C ∈ space k I W c t) :
    br z a (b+c) A (br z b c B C) ∈ space k I W (a+(b+c)) (r+(s+t)) ∧
    br z a (b+c) A (br z b c B C) =
      br z (a+b) c (br z a b A B) C + eps k a b • br z b (a+c) B (br z a c A C) :=
  ⟨bracket_space z ha (bracket_space z hb hc),
    jacobi z (mem_space.mp ha).1 (mem_space.mp hb).1 (mem_space.mp hc).1⟩

#print axioms cancellation
#print axioms jacobi_colour
#print axioms jacobi
#print axioms jacobi_weighted
end HigherReconstruction.OddRoof.DiscChart.Weight
end

