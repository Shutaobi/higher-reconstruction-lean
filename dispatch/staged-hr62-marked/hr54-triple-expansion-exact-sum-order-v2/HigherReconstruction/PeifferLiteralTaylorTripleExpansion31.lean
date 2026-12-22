import HigherReconstruction.BarVariation

/-! Finite expansion of the actual three-letter word read. No finite
dimension or restriction on the characteristic is used. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular
variable {k J U V : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

private theorem projected_letter_sum31 (P : Letters k J →ₗ[k] U) (x : Letters k J) :
    (x.sum fun j c => c • P (Finsupp.single j 1)) = P x := by
  calc
    (x.sum fun j c => c • P (Finsupp.single j 1)) =
        x.sum (fun j c => P (Finsupp.single j c)) := by
      apply Finsupp.sum_congr
      intro j _
      rw [← map_smul, Finsupp.smul_single', mul_one]
    _ = P x := by rw [← map_finsuppSum, Finsupp.sum_single]

theorem literal_projected_trilinear_sum31
    (P : Letters k J →ₗ[k] U) (B : U →ₗ[k] U →ₗ[k] U →ₗ[k] V)
    (x y z : Letters k J) :
    B (P x) (P y) (P z) =
      x.sum (fun a r => r • y.sum (fun b s =>
        s • z.sum (fun c t => t • B (P (Finsupp.single a 1))
          (P (Finsupp.single b 1)) (P (Finsupp.single c 1))))) := by
  have lx : B (P x) (P y) (P z) =
      x.sum (fun a r => r • B (P (Finsupp.single a 1)) (P y) (P z)) := by
    conv_lhs => rw [← projected_letter_sum31 P x]
    simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have ly (a : J) : B (P (Finsupp.single a 1)) (P y) (P z) =
      y.sum (fun b s => s • B (P (Finsupp.single a 1)) (P (Finsupp.single b 1)) (P z)) := by
    conv_lhs => rw [← projected_letter_sum31 P y]
    simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have lz (a b : J) : B (P (Finsupp.single a 1)) (P (Finsupp.single b 1)) (P z) =
      z.sum (fun c t => t • B (P (Finsupp.single a 1)) (P (Finsupp.single b 1))
        (P (Finsupp.single c 1))) := by
    conv_lhs => rw [← projected_letter_sum31 P z]
    simp only [Finsupp.sum, map_sum, map_smul]
  rw [lx]
  apply Finsupp.sum_congr
  intro a _
  rw [ly]
  apply congrArg (x a • ·)
  apply Finsupp.sum_congr
  intro b _
  rw [lz]

theorem literal_word_triple_read_sum31
    (F : Words k J →ₗ[k] V) (x y z : Letters k J) :
    F (letter x * letter y * letter z) =
      x.sum (fun a r => r • y.sum (fun b s =>
        s • z.sum (fun c t => t • F (word [a,b,c])))) := by
  have hl (q : Letters k J) : letter q = q.sum (fun a r => r • word [a]) := by
    unfold letter
    rw [Finsupp.linearCombination_apply]
  have left (v w : Words k J) :
      F (letter x * v * w) =
        x.sum (fun a r => r • F (word [a] * v * w)) := by
    rw [hl x]
    simp only [Finsupp.sum, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
  have middle (u w : Words k J) :
      F (u * letter y * w) =
        y.sum (fun b s => s • F (u * word [b] * w)) := by
    rw [hl y]
    simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc, map_sum, map_smul]
  have right (u v : Words k J) :
      F (u * v * letter z) =
        z.sum (fun c t => t • F (u * v * word [c])) := by
    rw [hl z]
    simp only [Finsupp.sum, Finset.mul_sum, mul_smul_comm, map_sum, map_smul]
  rw [left]
  apply Finsupp.sum_congr
  intro a _
  rw [middle]
  apply congrArg (x a • ·)
  apply Finsupp.sum_congr
  intro b _
  rw [right]
  apply congrArg (y b • ·)
  apply Finsupp.sum_congr
  intro c _
  simp only [← word_append, List.cons_append, List.nil_append]

#print axioms literal_projected_trilinear_sum31
#print axioms literal_word_triple_read_sum31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
