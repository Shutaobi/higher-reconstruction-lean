import D5GeoKMW4NativeSpecialization

/-! Carry the ordered incidences through the graph cut over the original
universal old v-chart, then read them at a point whose old coefficients
agree with the marked completed chart. No kernel or schematic image is
formed anew after the prescribed pullback. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
open W4Universal
open scoped BigOperators
universe u v w x
variable {K : Type u} [Field K]

private def pivotTail {A : Type*} [CommRing A] (l : Fin 5 → A) (j : Fin 4) : A :=
  ∏ k ∈ (Finset.univ : Finset (Fin 5)).filter (fun k => j.val < k.val), l k

private theorem pivotTail_step {A : Type*} [CommRing A] (l : Fin 5 → A) (j : Fin 3) :
    pivotTail l j.castSucc = l j.succ.castSucc * pivotTail l j.succ := by
  have hs : (Finset.univ : Finset (Fin 5)).filter (fun k => j.castSucc.val < k.val) =
      Insert.insert (j.succ.castSucc : Fin 5)
        ((Finset.univ : Finset (Fin 5)).filter (fun k => j.succ.val < k.val)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    change j.val < k.val ↔ k = (j.succ.castSucc : Fin 5) ∨ j.val + 1 < k.val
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
  unfold pivotTail
  rw [hs, Finset.prod_insert hnot]

def universalResidualFactor (K : Type u) [Field K] (j : Fin 5) : OldVChart K :=
  oldVCoeff K (ell K j)

def universalResidualTail (K : Type u) [Field K] (j : Fin 4) : OldVChart K :=
  pivotTail (universalResidualFactor K) j

theorem universalResidualTail_step (j : Fin 3) :
    universalResidualTail K j.castSucc =
      universalResidualFactor K j.succ.castSucc * universalResidualTail K j.succ :=
  pivotTail_step (universalResidualFactor K) j

theorem universalResidualFactor_reads_native (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 5) :
    w4OldNative c i (universalResidualFactor K j) = headFactor c i j := by
  rw [universalResidualFactor, w4OldNative_C, w4CartanNative_ell]

private theorem dense_incidence_with_tails {A F : Type*} [CommRing A] [CommRing F]
    (image : A →+* F) (l : Fin 5 → A) (y : A) (scale : Fin 4 → F) (j : Fin 3) :
    (scale j.castSucc * image (pivotTail l j.castSucc)) * (scale j.succ * image y) =
      image (l j.succ.castSucc) * (scale j.castSucc * image y) *
        (scale j.succ * image (pivotTail l j.succ)) := by
  rw [pivotTail_step, map_mul]
  ring

variable {B : Type w} [CommRing B] {F : Type v} [CommRing F]

theorem universalResidualIncidence_mem_original_graph_kernel
    (old : OldVChart K →+* B) (dense : B →+* F) (U V : Fin 4 → B) (scale : Fin 4 → F)
    (atU : ∀ j, dense (U j) = scale j * dense (old (oldVY K)))
    (atV : ∀ j, dense (V j) = scale j * dense (old (universalResidualTail K j)))
    (j : Fin 3) :
    V j.castSucc * U j.succ - old (universalResidualFactor K j.succ.castSucc) *
      U j.castSucc * V j.succ ∈ RingHom.ker dense := by
  rw [RingHom.mem_ker, map_sub, sub_eq_zero]
  simp only [map_mul, atU, atV]
  exact dense_incidence_with_tails (dense.comp old) (universalResidualFactor K) (oldVY K) scale j

theorem universalResidualIncidence_reads_native_pullback_point
    {L : Type x} [CommRing L] (c : K) (i : {z : K // z ^ 2 = -1})
    (old : OldVChart K →+* B) (dense : B →+* F) (point : B ⧸ RingHom.ker dense →+* L)
    (native : VChart c i →+* L)
    (actualSquare : point.comp ((Ideal.Quotient.mk (RingHom.ker dense)).comp old) =
      native.comp (w4OldNative c i))
    (U V : Fin 4 → B) (scale : Fin 4 → F)
    (atU : ∀ j, dense (U j) = scale j * dense (old (oldVY K)))
    (atV : ∀ j, dense (V j) = scale j * dense (old (universalResidualTail K j)))
    (j : Fin 3) :
    point (Ideal.Quotient.mk (RingHom.ker dense) (V j.castSucc)) *
      point (Ideal.Quotient.mk (RingHom.ker dense) (U j.succ)) =
    native (headFactor c i j.succ.castSucc) *
      point (Ideal.Quotient.mk (RingHom.ker dense) (U j.castSucc)) *
      point (Ideal.Quotient.mk (RingHom.ker dense) (V j.succ)) := by
  have hq := Ideal.Quotient.eq_zero_iff_mem.mpr
    (universalResidualIncidence_mem_original_graph_kernel old dense U V scale atU atV j)
  have hscalar : point (Ideal.Quotient.mk (RingHom.ker dense)
        (old (universalResidualFactor K j.succ.castSucc))) =
      native (headFactor c i j.succ.castSucc) := by
    have h := congrArg (fun f : OldVChart K →+* L => f (universalResidualFactor K j.succ.castSucc))
      actualSquare
    change point (Ideal.Quotient.mk (RingHom.ker dense) (old (universalResidualFactor K
      j.succ.castSucc))) = native (w4OldNative c i (universalResidualFactor K j.succ.castSucc)) at h
    rwa [universalResidualFactor_reads_native] at h
  exact sub_eq_zero.mp (by simpa only [map_sub, map_mul, map_zero, hscalar] using congrArg point hq)

#print axioms universalResidualTail_step
#print axioms universalResidualFactor_reads_native
#print axioms universalResidualIncidence_mem_original_graph_kernel
#print axioms universalResidualIncidence_reads_native_pullback_point

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
