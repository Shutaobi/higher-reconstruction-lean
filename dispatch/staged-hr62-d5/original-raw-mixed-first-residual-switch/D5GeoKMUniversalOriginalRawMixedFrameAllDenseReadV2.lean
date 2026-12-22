import D5GeoKMUniversalOriginalRawMixedFrameAnchorOriented

/-! Actual mixed graph transport, using a canonical v anchor on its own
residual frame. This uses two certified raw ambient cocycle triangles
and one certified literal v/v comparison. Neither direction unfolds the
actual U evaluator into the V evaluator, nor needs a Boolean case
split on deep ring hom types. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch
universe u v

private theorem anchorReadCompose {A : Type u} [CommRing A] {B : Type v} [CommRing B]
    (F G : A →+* B) (ab bB aA AB aB : A →+* A)
    (hb : bB.comp ab = aB) (ha : AB.comp aA = aB)
    (h : G.comp AB = F) :
    (G.comp bB).comp ab = F.comp aA := by
  apply RingHom.ext
  intro x
  change G (bB (ab x)) = F (aA x)
  have hb' : bB (ab x) = aB x := DFunLike.congr_fun hb x
  have ha' : AB (aA x) = aB x := DFunLike.congr_fun ha x
  calc
    _ = G (aB x) := congrArg G hb'
    _ = G (AB (aA x)) := congrArg G ha'.symm
    _ = _ := DFunLike.congr_fun h (aA x)

variable (K : Type u) [Field K] [CharZero K]

private theorem actualRawProjectiveVReference_same_dense
    (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (hab : originalVFrameDiff a.residual b.residual ⊆ J) :
    (actualRawMixedVFrameDense K b.residual J).comp
      (actualRawProjectiveFrameTransition K (rawProjectiveVReference a) (rawProjectiveVReference b) J) =
      actualRawMixedVFrameDense K a.residual J := by
  change (actualRawMixedVFrameDense K b.residual J).comp
    (actualRawProjectiveFrameTransition K ⟨true, a.residual⟩ ⟨true, b.residual⟩ J) =
    actualRawMixedVFrameDense K a.residual J
  rw [actualRawProjectiveFrameTransition_vv]
  exact actualRawMixedVResidual_same_dense_read K a.residual b.residual J hab

theorem actualRawProjectiveFrameTransition_same_dense
    (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (hab : originalVFrameDiff a.residual b.residual ⊆ J) :
    (actualRawProjectiveFrameDense K b J).comp (actualRawProjectiveFrameTransition K a b J) =
      actualRawProjectiveFrameDense K a J := by
  let av := rawProjectiveVReference a
  let bv := rawProjectiveVReference b
  let e := fun x y : RawOriginalProjectiveFrame => actualRawProjectiveFrameTransition K x y J
  let F := actualRawMixedVFrameDense K a.residual J
  let G := actualRawMixedVFrameDense K b.residual J
  have h1 : (e b bv).comp (e a b) = e a bv :=
    actualRawProjectiveFrame_cocycle K a b bv J hab (rawProjectiveVReference_diff_subset b J)
  have h2 : (e av bv).comp (e a av) = e a bv :=
    actualRawProjectiveFrame_cocycle K a av bv J (rawProjectiveVReference_diff_subset a J) hab
  have h3 : G.comp (e av bv) = F := actualRawProjectiveVReference_same_dense K a b J hab
  change (G.comp (e b bv)).comp (e a b) = F.comp (e a av)
  exact anchorReadCompose F G (e a b) (e b bv) (e a av) (e av bv) (e a bv) h1 h2 h3

theorem actualRawProjectiveFrameTransition_same_kernel
    (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (hab : originalVFrameDiff a.residual b.residual ⊆ J) :
    Ideal.comap (actualRawProjectiveFrameTransition K a b J)
      (RingHom.ker (actualRawProjectiveFrameDense K b J)) =
    RingHom.ker (actualRawProjectiveFrameDense K a J) := by
  rw [RingHom.comap_ker, actualRawProjectiveFrameTransition_same_dense K a b J hab]

#print axioms actualRawProjectiveFrameTransition_same_dense
#print axioms actualRawProjectiveFrameTransition_same_kernel

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
