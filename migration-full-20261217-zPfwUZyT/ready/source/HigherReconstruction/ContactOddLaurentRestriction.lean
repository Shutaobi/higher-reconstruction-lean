import HigherReconstruction.ContactBarAdjacent

/-! The discrete odd diagonal squared, for the actual signed pair product.
This is the algebraic two-term restriction identity needed by the even
subalgebra comparison, not a statement about full Hochschild restriction. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.OddLaurent

open Finsupp HigherReconstruction.AbsoluteFixture
open HigherReconstruction.ContactFormal.BarAdjacent (parity_add)

variable {k : Type*} [Field k]

theorem difference_single (n p : ℤ) (x : k) :
    rightDifference n (single p x) =
      single (p+1) (parity k (n-p)*x) - single p (parity k (n-p)*x) := by
  simp [rightDifference,diffS_apply,parity]

theorem right_square_single (n p : ℤ) (x : k) :
    rightDifference (n+1) (rightDifference n (single p x)) =
      single (p+2) x - single p x := by
  have e₁ : n+1-(p+1) = n-p := by ring
  have e₂ : n+1-p = (n-p)+1 := by ring
  have e₃ : p+1+1 = p+2 := by ring
  have e₄ : parity k 1 = -1 := by simp [parity]
  rw [difference_single,map_sub,difference_single,difference_single,e₁,e₂,e₃,
    parity_add,e₄,mul_neg_one,neg_mul,← mul_assoc,parity_sq,one_mul]
  simp only [single_neg]
  abel

def evenStep : Laurent k →ₗ[k] Laurent k := Finsupp.lsum k
  (fun p : ℤ => Finsupp.lsingle (p+2) - Finsupp.lsingle p)

@[simp] theorem evenStep_single (p : ℤ) (c : k) :
    evenStep (single p c) = single (p+2) c - single p c := by
  rw [evenStep,lsum_single]
  rfl

theorem right_square (n : ℤ) :
    (rightDifference (k:=k) (n+1)).comp (rightDifference n) = evenStep := by
  apply Finsupp.lhom_ext
  intro p x
  simpa only [LinearMap.comp_apply,evenStep_single] using right_square_single n p x

theorem pair_right_period : pairMulSign k (0,1) (0,1) = -1 := by norm_num [pairMulSign]

def embedEven : Laurent k →ₗ[k] Laurent k := Finsupp.lmapDomain k k (fun p : ℤ => 2*p)

@[simp] theorem embedEven_single (p : ℤ) (x : k) :
    embedEven (single p x) = single (2*p) x := mapDomain_single

theorem evenEmbedding_step : (evenStep (k:=k)).comp embedEven = embedEven.comp diffS := by
  apply Finsupp.lhom_ext
  intro p x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,embedEven_single,evenStep_single,diffS_apply,
    map_sub,sMul_single,embedEven_single,embedEven_single]
  have h : 2*p+2 = 2*(p+1) := by ring
  rw [h]

/-- The single degree-one comparison map in the actual discrete coordinates
is the odd difference after inclusion. Its boundary is the even difference
followed by the degree-zero inclusion. -/
theorem restriction_chain (n : ℤ) :
    (rightDifference (k:=k) (n+1)).comp ((rightDifference n).comp embedEven) =
      embedEven.comp diffS := by
  rw [← LinearMap.comp_assoc,right_square,evenEmbedding_step]

/-- Degree-d Hom evaluation of D at the odd generator, whose image has
degree d+1. The outer homogeneous-Hom sign therefore depends on d but
the right multiplication sign depends on d+1. -/
def edgeRestriction (d : ℤ) (c : k) : k :=
  parity k d * (actSign k (1,0) (d+1) * c - actSign k (0,1) (d+1) * c)

theorem edge_even (d : ℤ) (h : Even d) (c : k) : edgeRestriction d c = 2*c := by
  have o : Odd (d+1) := h.add_odd (by decide)
  simp [edgeRestriction,actSign,parity,h.neg_one_zpow,o.neg_one_zpow]
  ring

theorem edge_odd (d : ℤ) (h : Odd d) (c : k) : edgeRestriction d c = 0 := by
  have e : Even (d+1) := h.add_odd (by decide)
  simp [edgeRestriction,actSign, e.neg_one_zpow]

theorem edge_even_equiv [CharZero k] (d : ℤ) (h : Even d) :
    Function.Bijective (edgeRestriction (k:=k) d) := by
  constructor
  · intro a b e
    rw [edge_even d h,edge_even d h] at e
    exact mul_left_cancel₀ (by norm_num : (2:k) ≠ 0) e
  · intro c
    refine ⟨c/2,?_⟩
    rw [edge_even d h]
    field_simp

#print axioms right_square_single
#print axioms right_square
#print axioms pair_right_period
#print axioms restriction_chain
#print axioms edge_even
#print axioms edge_odd
#print axioms edge_even_equiv
end HigherReconstruction.ContactFormal.OddLaurent
