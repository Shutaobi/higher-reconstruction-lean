import HigherReconstruction.OddRoofInner

/-! Support audit of the explicit homotopy. Every nonzero coefficient
comes from inserting q and translating the output by one power. Thus H
decreases arity and Lie degree by one, preserving the unsuspended internal
shift and exterior-degree change separately. -/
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

def raiseQ {T : Type*} (a : T × ℤ) : T × ℤ := (a.1,a.2+1)
def lowerQ {T : Type*} (a : T × ℤ) : T × ℤ := (a.1,-1+a.2)

theorem inverse_basis (a : P.S × ℤ) : Qi k I * P.odd a =
    koszulSign k (-1*(P.g a.1+1)) • P.odd (lowerQ a) := by
  have hi : Qi k I = side (-1) (1 : Exterior k I) := by
    rw [show (-1:ℤ) = 2*(-1)+1 by norm_num,side_odd]
    rfl
  rw [hi,P.odd_eq,P.odd_eq,side_mul _ _ _ _ _ (P.repr_sign a.1),one_mul]
  rfl

theorem translate_single (a : P.S × ℤ) (c : k) :
    (innerUnit P).R (Finsupp.single a c) =
      (koszulSign k (-1*(P.g a.1+1))) • Finsupp.single (lowerQ a) c := by
  apply P.odd.repr.symm.injective
  change P.odd.repr.symm ((dg₁ P).mul (invLetter P) (Finsupp.single a c)) = _
  rw [decode_mul,decode_i,unrepr,mul_smul_comm,inverse_basis,map_smul,unrepr,smul_comm]

theorem translate_coefficient (x : L k (P.S × ℤ)) (a : P.S × ℤ) :
    (innerUnit P).R x a = koszulSign k (-1*(P.g a.1+1)) * x (raiseQ a) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y z ey ez => rw [map_add,Finsupp.add_apply,ey,ez,Finsupp.add_apply,mul_add (koszulSign k _)]
  | single b t =>
    rw [translate_single,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply,Finsupp.single_apply]
    have e : lowerQ b = a ↔ b = raiseQ a := by
      obtain ⟨u,i⟩ := b
      obtain ⟨v,j⟩ := a
      simp only [lowerQ,raiseQ,Prod.mk.injEq,show -1+i=j ↔ i=j+1 by omega]
    simp only [e]
    split
    · subst b; rfl
    · rw [mul_zero,mul_zero]

theorem put_origin {f : Taylor.Co k (P.S × ℤ)} {w : List (P.S × ℤ)} {a : P.S × ℤ}
    (h : a ∈ (Twist.eps f ((innerUnit P).T (word w))).support) :
    ∃ l r, l ++ r = w ∧ a ∈ (f (l ++ (P.u,1)::r)).support := by
  by_contra hn
  apply Finsupp.mem_support_iff.mp h
  change (Finsupp.lapply a : L k (P.S × ℤ) →ₗ[k] k) (Twist.eps f
    (Characteristic.put chargeQ 1 (letter₀ k (P.u,1)) (word w))) = 0
  rw [put_splits,map_list_sum,map_list_sum,List.map_map,List.map_map]
  apply List.sum_eq_zero
  intro b hb
  obtain ⟨⟨l,r⟩,hl,rfl⟩ := List.mem_map.mp hb
  have e : f (l ++ (P.u,1)::r) a = 0 := by
    by_contra hv
    exact hn ⟨l,r,mem_splits.mp hl,Finsupp.mem_support_iff.mpr hv⟩
  simp only [Function.comp_apply,Characteristic.signOp_word,smul_mul_assoc,map_smul,
    Twist.eps_insert,letter₀,Finsupp.linearCombination_single,one_smul,Finsupp.lapply_apply,
    e,smul_zero]

theorem K_origin {f : Taylor.Co k (P.S × ℤ)} {w : List (P.S × ℤ)} {a : P.S × ℤ}
    (h : a ∈ (K P f w).support) :
    ∃ l r, l ++ r = w ∧ raiseQ a ∈ (f (l ++ (P.u,1)::r)).support := by
  rw [K,LinearMap.smul_apply,Pi.smul_apply] at h
  have j := Finsupp.mem_support_iff.mp (Finsupp.support_smul h)
  rw [Twist.UnitTwist.H_eval,translate_coefficient] at j
  exact put_origin P (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul j))

theorem same_changes (l r : List (P.S × ℤ)) (a : P.S × ℤ) :
    changeInt P true (l ++ (P.u,1)::r) (raiseQ a) = changeInt P true (l++r) a ∧
    changeExt P (l ++ (P.u,1)::r) (raiseQ a) = changeExt P (l++r) a := by
  have e : internal P true (P.u,1) = 1 := by simp [internal,wt,step,P.unit_grade]
  have j : exterior P (P.u,1) = 0 := by simp [exterior,P.size_unit]
  have b : internal P true (raiseQ a) = internal P true a + 1 := by
    simp only [internal,wt,step,raiseQ,one_mul]
    omega
  have c : exterior P (raiseQ a) = exterior P a := rfl
  simp only [changeInt,changeExt,degree_append,b,c]
  change _ - (_ + (internal P true (P.u,1) + degree (internal P true) r)) = _ ∧
    _ - (_ + (exterior P (P.u,1) + degree (exterior P) r)) = _
  rw [e,j]
  constructor <;> omega

theorem K_filtered {M s : ℤ} {f : Taylor.Co k (P.S × ℤ)} (h : Filtered P M s true f) :
    Filtered P M s true (K P f) := by
  intro w a ha
  obtain ⟨l,r,rfl,hb⟩ := K_origin P ha
  have he := h _ _ hb
  rw [weight,(same_changes P l r a).1,(same_changes P l r a).2] at he
  exact he

def Sector (n : ℕ) (i a : ℤ) (f : Taylor.Co k (P.S × ℤ)) : Prop :=
  ∀ w, ∀ z ∈ (f w).support, w.length = n ∧ changeInt P true w z = i ∧ changeExt P w z = a

theorem K_sector {n : ℕ} {i a : ℤ} {f : Taylor.Co k (P.S × ℤ)}
    (h : Sector P (n+1) i a f) : Sector P n i a (K P f) := by
  intro w z hz
  obtain ⟨l,r,rfl,hb⟩ := K_origin P hz
  have he := h _ _ hb
  rw [(same_changes P l r z).1,(same_changes P l r z).2,List.length_append,List.length_cons] at he
  exact ⟨by rw [List.length_append]; omega,he.2⟩

theorem K_zero_ary {i a : ℤ} {f : Taylor.Co k (P.S × ℤ)} (h : Sector P 0 i a f) :
    K P f = 0 := by
  funext w
  apply Finsupp.ext
  intro z
  by_contra hz
  obtain ⟨l,r,rfl,hb⟩ := K_origin P (f:=f) (w:=w) (a:=z) (Finsupp.mem_support_iff.mpr hz)
  have he := (h _ _ hb).1
  rw [List.length_append,List.length_cons] at he
  omega

#print axioms translate_coefficient
#print axioms K_origin
#print axioms same_changes
#print axioms K_filtered
#print axioms K_sector
#print axioms K_zero_ary
end Taylor
end HigherReconstruction.OddRoof
