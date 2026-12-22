import HigherReconstruction.D5FormalTangent
import HigherReconstruction.D5OrdinaryLeading

/-! The real H_c has ordinary quadratic part X² and cubic part YZ²,
not merely those parts after replacing it by its weighted initial form. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.OrdinaryFamilyJet
open V Singular
open MvPowerSeries (X C)
variable {K : Type*} [Field K] [CharZero K]
local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)
local notation "m" => ordinary K
local notation "q" => Ideal.Quotient.mk ((ordinary K)^4)

omit [CharZero K] in
theorem coord_mem (j : V) : (X j : S K) ∈ m :=
  Ideal.subset_span ⟨j,rfl⟩

omit [CharZero K] in
theorem root_mem2 (c : K) (a b d e f : ℤ) :
    (rootCore C 𝕋 c a b d e f : S K) ∈ m^2 := by
  unfold rootCore
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (coord_mem t) 2)

omit [CharZero K] in
theorem root_sq (c : K) (a b d e f : ℤ) :
    (rootCore C 𝕋 c a b d e f : S K)*(rootCore C 𝕋 c a b d e f) ∈ m^4 := by
  rw [show (4:ℕ)=2+2 from rfl,pow_add]
  exact Ideal.mul_mem_mul (root_mem2 c a b d e f) (root_mem2 c a b d e f)

theorem P_zero (c : K) : q (P_c c) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [P_c,roots_core,orderedRoots]
  simp only [List.prod_cons,List.prod_nil,mul_one]
  have h : b1 C 𝕋 c * b2 C 𝕋 c ∈ m^4 := by
    rw [show (4:ℕ)=2+2 from rfl,pow_add]
    exact Ideal.mul_mem_mul (root_mem2 c 1 (-1) 2 3 4) (root_mem2 c (-1) 1 2 3 4)
  simpa only [mul_assoc] using
    Ideal.mul_mem_right (b3 C 𝕋 c * (b4 C 𝕋 c * b5 C 𝕋 c)) (m^4) h

theorem E_pos_zero (c : K) (i : Fin 4) : q (E_c c (i.val+1)) = 0 := by
  have h1 : q (b1 C 𝕋 c * b1 C 𝕋 c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (root_sq c 1 (-1) 2 3 4)
  have h2 : q (b2 C 𝕋 c * b2 C 𝕋 c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (root_sq c (-1) 1 2 3 4)
  have h3 : q (b3 C 𝕋 c * b3 C 𝕋 c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (root_sq c 2 1 (-1) 3 4)
  have h4 : q (b4 C 𝕋 c * b4 C 𝕋 c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (root_sq c 3 1 (-1) 2 4)
  have h5 : q (b5 C 𝕋 c * b5 C 𝕋 c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (root_sq c 4 1 (-1) 2 3)
  have h1' : q (b1 C 𝕋 c) * q (b1 C 𝕋 c) = 0 := by rw [← map_mul,h1]
  have h2' : q (b2 C 𝕋 c) * q (b2 C 𝕋 c) = 0 := by rw [← map_mul,h2]
  have h3' : q (b3 C 𝕋 c) * q (b3 C 𝕋 c) = 0 := by rw [← map_mul,h3]
  have h4' : q (b4 C 𝕋 c) * q (b4 C 𝕋 c) = 0 := by rw [← map_mul,h4]
  have h5' : q (b5 C 𝕋 c) * q (b5 C 𝕋 c) = 0 := by rw [← map_mul,h5]
  fin_cases i <;> simp [E_c,roots_core,orderedRoots,elemS,readEntry,List.zipWith,
    h1',h2',h3',h4',h5']

theorem G_zero (c : K) : q (G_c c 𝕐) = 0 := by
  have hY : q (𝕐^4) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow (coord_mem y) 4)
  have h1 : q (E_c c 1) = 0 := E_pos_zero c 0
  have h2 : q (E_c c 2) = 0 := E_pos_zero c 1
  have h3 : q (E_c c 3) = 0 := E_pos_zero c 2
  have h4 : q (E_c c 4) = 0 := E_pos_zero c 3
  unfold G_c
  rw [map_add,map_sub,map_add,map_sub,map_mul,map_mul,map_mul,map_mul,hY,h1,h2,h3,h4]
  simp

theorem family_mod_four (c : K) :
    (H_c c : S K) - (𝕏^2 + 𝕐*ℤz^2) ∈ m^4 := by
  apply Ideal.Quotient.eq.mp
  simp [H_c,P_zero,G_zero]

end HigherReconstruction.D5Contact.Formal.OrdinaryFamilyJet
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryFamilyJet.P_zero
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryFamilyJet.E_pos_zero
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryFamilyJet.family_mod_four
