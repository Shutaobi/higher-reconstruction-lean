import D5GeoKMResidualIncidenceAffineKernel
import D5GeoKMResidualPivotPointCover

/-! Transfer the actual adjacent incidences from the dense affine map to
each field-valued point of its kernel cut, and then apply the five ordered
pivot cover. The normalization U_j=1 or V_j=1 is the literal standard
affine chart normalization on each original projective factor. This
does not replace the separate identification of the original graph cut. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
universe u v w x
variable {K : Type u} [Field K] {B : Type w} [CommRing B] {F : Type v} [CommRing F]

theorem actualResidualAffineKernel_fivePivotCover {L : Type x} [Field L]
    (c : K) (i : {z : K // z ^ 2 = -1}) (old : VChart c i →+* B)
    (dense : B →+* F) (point : B ⧸ RingHom.ker dense →+* L)
    (U V : Fin 4 → B) (scale : Fin 4 → F)
    (atU : ∀ j, dense (U j) = scale j * dense (old (headYPrime c i)))
    (atV : ∀ j, dense (V j) = scale j * dense (old (actualResidualProjectiveTail c i j)))
    (standard : ∀ j, U j = 1 ∨ V j = 1) :
    ∃ k : Fin 5, OnResidualPivot
      (fun j => point (Ideal.Quotient.mk (RingHom.ker dense) (U j)))
      (fun j => point (Ideal.Quotient.mk (RingHom.ker dense) (V j))) k := by
  let read : B →+* L := point.comp (Ideal.Quotient.mk (RingHom.ker dense))
  refine actual_residual_five_pivot_point_cover c i (read.comp old)
    (fun j => read (U j)) (fun j => read (V j)) ?_ ?_
  · intro j
    rcases standard j with hu | hv
    · left
      rw [hu, map_one]
      exact one_ne_zero
    · right
      rw [hv, map_one]
      exact one_ne_zero
  · intro j
    exact actualResidualIncidence_on_affine_graph_kernel_point c i old dense point U V scale atU atV j

#print axioms actualResidualAffineKernel_fivePivotCover

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
