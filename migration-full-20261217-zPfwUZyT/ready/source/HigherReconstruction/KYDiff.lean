import HigherReconstruction.KYGrade

/-!
# Differential on completed words, and its continuity from finite rows
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace KY
open Chain Substitution
variable {K L : Type u} [Fintype J] [Fintype K] [Fintype L]

variable {W : Series k J} (G : Gamma (bouquet J) W)

def differential : Module.End k (Big k J) :=
  (unpack k J).symm.toLinearMap.comp (G.gr.d.comp (unpack k J).toLinearMap)

theorem unpack_diff (x : Big k J) :
    unpack k J (differential G x) = G.gr.d (unpack k J x) :=
  (unpack k J).apply_symm_apply _

theorem diff_closed {x : Big k J} (hx : x ∈ degree G 0) : differential G x = 0 := by
  apply (unpack k J).injective
  rw [unpack_diff,map_zero]
  exact closed G ((degree_mem G _ _).mp hx)

theorem diff_mul {n : ℤ} {x : Big k J} (hx : x ∈ degree G n) (y : Big k J) :
    differential G (x*y) =
    differential G x * y + Discrete.parity k n • (x * differential G y) := by
  apply (unpack k J).injective
  rw [unpack_diff,map_add,map_smul,unpack_mul G,unpack_mul G,unpack_mul G,
    unpack_diff,unpack_diff,G.ambient.deriv ((degree_mem G _ _).mp hx)]

theorem diff_left {x : Big k J} (hx : x ∈ degree G 0) (y : Big k J) :
    differential G (x*y) = x * differential G y := by
  rw [diff_mul G hx,diff_closed G hx,zero_mul,zero_add]
  simp [Discrete.parity]

theorem diff_right {n : ℤ} {x y : Big k J} (hx : x ∈ degree G n) (hy : y ∈ degree G 0) :
    differential G (x*y) = differential G x * y := by
  rw [diff_mul G hx,diff_closed G hy,mul_zero,smul_zero,add_zero]

theorem diff_cts (n : ℕ) :
    ∃ m, ∀ x y : Big k J, Van m (x-y) → Van n (differential G x - differential G y) := by
  choose s hs using G.continuous
  let t := (short (Tag J) n).biUnion (fun w => s (path w))
  refine ⟨t.sup (fun p => p.arrows.length) + 1,?_⟩
  intro x y h w hw
  rw [map_sub,sub_eq_zero]
  change unpack k J (differential G x) (path w) = unpack k J (differential G y) (path w)
  rw [unpack_diff,unpack_diff]
  apply hs (path w)
  intro p hp
  have hm : p ∈ t := Finset.mem_biUnion.mpr ⟨w,(short_iff _ _).mpr hw,hp⟩
  have ht := h p.arrows (Nat.lt_succ_of_le (Finset.le_sup (f:=fun q : Y J => q.arrows.length) hm))
  rw [map_sub,sub_eq_zero] at ht
  exact ht

#print axioms diff_mul
#print axioms diff_cts
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
