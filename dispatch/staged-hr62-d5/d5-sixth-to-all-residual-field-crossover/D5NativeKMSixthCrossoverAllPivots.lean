import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fin.Basic

/-!
Exact point-coordinate calculation on the overlap of the original u/v
first blowup charts. The u-side product P_u is a unit; its transported
value over v=1 is P_v = U^5 P_u. Then the residual old equation and the
actual homogeneous positive rows force both coordinates in every one of
the four projective factors to be nonzero. This point-level lemma neither
constructs the projective extension on A_u nor proves representability of
the original manuscript's scheme by these models.
-/

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
open scoped BigOperators
universe u
variable {F : Type u} [Field F]

def kmFirstCrossoverPu (b : Fin 5 → F) (v : F) : F :=
  ∏ j, (1 + b j * v)

def kmFirstCrossoverPv (b : Fin 5 → F) (u : F) : F :=
  ∏ j, (u + b j)

def kmFirstCrossoverTail (b : Fin 5 → F) (u : F) (j : Fin 4) : F :=
  ∏ k ∈ (Finset.univ.filter (fun k : Fin 5 => j.val < k.val)), (u + b k)

/-- The exact Cartan product under the original reciprocal old-chart ratios. -/
theorem kmFirstCrossover_product (b : Fin 5 → F) (u v : F) (huv : u * v = 1) :
    kmFirstCrossoverPv b u = u ^ 5 * kmFirstCrossoverPu b v := by
  unfold kmFirstCrossoverPv kmFirstCrossoverPu
  calc
    _ = ∏ j : Fin 5, (u * (1 + b j * v)) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [mul_add, mul_one, mul_left_comm u (b j) v, huv, mul_one]
    _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

/-- On the same old overlap every residual normalized homogeneous pair is in both standard opens. -/
theorem kmFirstCrossover_all_residual_coords
    (b : Fin 5 → F) (u v x y : F) (U V : Fin 4 → F)
    (huv : u * v = 1) (hPu : kmFirstCrossoverPu b v ≠ 0) (hTwo : (2 : F) ≠ 0)
    (hold : x * y + 2 * kmFirstCrossoverPv b u = 0)
    (hUV : ∀ j, U j ≠ 0 ∨ V j ≠ 0)
    (hrow : ∀ j, y * V j = U j * kmFirstCrossoverTail b u j) :
    ∀ j, U j ≠ 0 ∧ V j ≠ 0 := by
  have hu : u ≠ 0 := by
    intro h
    rw [h, zero_mul] at huv
    exact zero_ne_one huv
  have hPv : kmFirstCrossoverPv b u ≠ 0 := by
    rw [kmFirstCrossover_product b u v huv]
    exact mul_ne_zero (pow_ne_zero _ hu) hPu
  have hLy : ∀ k : Fin 5, u + b k ≠ 0 := by
    intro k
    exact Finset.prod_ne_zero_iff.mp hPv k (Finset.mem_univ k)
  have hy : y ≠ 0 := by
    intro h
    have he : 2 * kmFirstCrossoverPv b u = 0 := by
      simpa only [h, mul_zero, zero_add] using hold
    exact mul_ne_zero hTwo hPv he
  intro j
  have ht : kmFirstCrossoverTail b u j ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    exact hLy k
  have hU : U j ≠ 0 := by
    intro h
    have he : y * V j = 0 := by simpa only [h, zero_mul] using hrow j
    have hz : V j = 0 := (mul_eq_zero.mp he).resolve_left hy
    exact (hUV j).elim (fun hj => hj h) (fun hj => hj hz)
  refine ⟨hU, ?_⟩
  intro h
  have he : U j * kmFirstCrossoverTail b u j = 0 := by
    simpa only [h, mul_zero] using (hrow j).symm
  exact mul_ne_zero hU ht he

/-- Hence the actual u/v overlap is in each of the five residual ratio patterns. -/
theorem kmFirstCrossover_every_pivot
    (b : Fin 5 → F) (u v x y : F) (U V : Fin 4 → F)
    (huv : u * v = 1) (hPu : kmFirstCrossoverPu b v ≠ 0) (hTwo : (2 : F) ≠ 0)
    (hold : x * y + 2 * kmFirstCrossoverPv b u = 0)
    (hUV : ∀ j, U j ≠ 0 ∨ V j ≠ 0)
    (hrow : ∀ j, y * V j = U j * kmFirstCrossoverTail b u j) :
    ∀ (r : Fin 5) (j : Fin 4), if j.val < r.val then U j ≠ 0 else V j ≠ 0 := by
  intro r j
  have hj := kmFirstCrossover_all_residual_coords b u v x y U V huv hPu hTwo hold hUV hrow j
  split_ifs
  · exact hj.1
  · exact hj.2

#print axioms kmFirstCrossover_product
#print axioms kmFirstCrossover_all_residual_coords
#print axioms kmFirstCrossover_every_pivot

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
