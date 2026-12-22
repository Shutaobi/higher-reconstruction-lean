import D5GeoKMResidualHeadEvalOnly

/-! The actual D5 residual homogeneous adjacent incidence survives the
affine dense-map kernel. On an original projective chart the two
homogeneous coordinates may be normalized by a common chart factor.
The original head y′, ordered factors ℓ and all named tails are preserved.
This is an affine kernel-cut statement, not an assertion of global graph
realization. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
open scoped BigOperators
universe u v w x
variable {K : Type u} [Field K]

/-- The tail for the original factor [u_(j+1):v_(j+1)] = [y′:tail_(j+1)]. -/
def actualResidualProjectiveTail (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) : VChart c i :=
  ∏ k ∈ (Finset.univ : Finset (Fin 5)).filter (fun k => j.val < k.val), headFactor c i k

theorem actualResidualProjectiveTail_step (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 3) :
    actualResidualProjectiveTail c i j.castSucc =
      headFactor c i j.succ.castSucc * actualResidualProjectiveTail c i j.succ := by
  have hs : (Finset.univ : Finset (Fin 5)).filter (fun k => j.castSucc.val < k.val) =
      insert j.succ.castSucc ((Finset.univ : Finset (Fin 5)).filter (fun k => j.succ.val < k.val)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_castSucc,
      Fin.val_succ]
    constructor
    · intro hk
      by_cases h : k.val = j.val + 1
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (by omega)
    · rintro (rfl | hk)
      · exact Nat.lt_succ_self j.val
      · omega
  have hnot :
      j.succ.castSucc ∉ (Finset.univ : Finset (Fin 5)).filter (fun k => j.succ.val < k.val) := by
    simp
  unfold actualResidualProjectiveTail
  rw [hs, Finset.prod_insert hnot]

theorem actualResidualIncidence_literalDense {F : Type v} [CommRing F]
    (c : K) (i : {z : K // z ^ 2 = -1}) (image : VChart c i →+* F) (scale : Fin 4 → F)
    (j : Fin 3) :
    (scale j.castSucc * image (actualResidualProjectiveTail c i j.castSucc)) *
      (scale j.succ * image (headYPrime c i)) =
    image (headFactor c i j.succ.castSucc) * (scale j.castSucc * image (headYPrime c i)) *
      (scale j.succ * image (actualResidualProjectiveTail c i j.succ)) := by
  rw [actualResidualProjectiveTail_step, map_mul]
  ring

variable {B : Type w} [CommRing B] {F : Type v} [CommRing F]

theorem actualResidualIncidence_mem_affine_graph_kernel
    (c : K) (i : {z : K // z ^ 2 = -1}) (old : VChart c i →+* B)
    (dense : B →+* F) (U V : Fin 4 → B) (scale : Fin 4 → F)
    (atU : ∀ j, dense (U j) = scale j * dense (old (headYPrime c i)))
    (atV : ∀ j, dense (V j) = scale j * dense (old (actualResidualProjectiveTail c i j)))
    (j : Fin 3) :
    V j.castSucc * U j.succ - old (headFactor c i j.succ.castSucc) * U j.castSucc * V j.succ ∈
      RingHom.ker dense := by
  rw [RingHom.mem_ker, map_sub, sub_eq_zero]
  simpa only [map_mul, atU, atV, RingHom.comp_apply] using
    actualResidualIncidence_literalDense c i (dense.comp old) scale j

theorem actualResidualIncidence_on_affine_graph_kernel_point
    {L : Type x} [CommRing L]
    (c : K) (i : {z : K // z ^ 2 = -1}) (old : VChart c i →+* B)
    (dense : B →+* F) (point : B ⧸ RingHom.ker dense →+* L)
    (U V : Fin 4 → B) (scale : Fin 4 → F)
    (atU : ∀ j, dense (U j) = scale j * dense (old (headYPrime c i)))
    (atV : ∀ j, dense (V j) = scale j * dense (old (actualResidualProjectiveTail c i j)))
    (j : Fin 3) :
    point (Ideal.Quotient.mk (RingHom.ker dense) (V j.castSucc)) *
      point (Ideal.Quotient.mk (RingHom.ker dense) (U j.succ)) =
    point (Ideal.Quotient.mk (RingHom.ker dense) (old (headFactor c i j.succ.castSucc))) *
      point (Ideal.Quotient.mk (RingHom.ker dense) (U j.castSucc)) *
      point (Ideal.Quotient.mk (RingHom.ker dense) (V j.succ)) := by
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr
    (actualResidualIncidence_mem_affine_graph_kernel c i old dense U V scale atU atV j)
  exact sub_eq_zero.mp (by simpa only [map_sub, map_mul, map_zero] using congrArg point h)

#print axioms actualResidualProjectiveTail_step
#print axioms actualResidualIncidence_literalDense
#print axioms actualResidualIncidence_mem_affine_graph_kernel
#print axioms actualResidualIncidence_on_affine_graph_kernel_point

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
