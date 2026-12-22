import D5GeoKMOriginalResidualGraphTransition

/-! The actual original graph-closure overlap quotient in the old v-chart.
The ambient ratio inversion induces a genuine isomorphism of the two
kernels' quotient rings on the entire overlap; it is not postulated
on a dense open only. Both old C_v arrows are preserved. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open W4Universal
variable (K : Type u) [Field K] [CharZero K]
variable (r s : Fin 5)

abbrev leftGraphIdeal := RingHom.ker (localizedGraphGamma K r (changingSlots r s))
abbrev rightGraphIdeal := RingHom.ker (localizedGraphGamma K s (changingSlots r s))
abbrev LeftGraphOverlap := AmbientOverlap K (changingSlots r s) ⧸ leftGraphIdeal K r s
abbrev RightGraphOverlap := AmbientOverlap K (changingSlots r s) ⧸ rightGraphIdeal K r s

private theorem flip_preserves_left (hrs : r ≤ s)
    (a : AmbientOverlap K (changingSlots r s))
    (h : a ∈ leftGraphIdeal K r s) :
    ambientProjectiveSwitch K (changingSlots r s) a ∈ rightGraphIdeal K r s := by
  change a ∈ Ideal.comap (ambientProjectiveSwitch K (changingSlots r s))
    (rightGraphIdeal K r s)
  rw [original_graph_ambient_kernel_transport K r s hrs]
  exact h

/-- Transport the right ideal backwards using the same checked
involution. Elaborate the double comap on an opaque carrier, before
instantiating with the actual graph kernels. -/
private theorem reverse_mem_of_involution {A : Type u} [CommRing A]
    (I J : Ideal A) (f : A →+* A) (hIJ : Ideal.comap f J = I)
    (hf : f.comp f = RingHom.id A) (a : A) (ha : a ∈ J) : f a ∈ I := by
  rw [← hIJ]
  change f (f a) ∈ J
  have e : f (f a) = a := DFunLike.congr_fun hf a
  rwa [e]

private theorem flip_preserves_right (hrs : r ≤ s)
    (a : AmbientOverlap K (changingSlots r s))
    (h : a ∈ rightGraphIdeal K r s) :
    ambientProjectiveSwitch K (changingSlots r s) a ∈ leftGraphIdeal K r s :=
  reverse_mem_of_involution (leftGraphIdeal K r s) (rightGraphIdeal K r s)
    (ambientProjectiveSwitch K (changingSlots r s))
    (original_graph_ambient_kernel_transport K r s hrs)
    (ambientProjectiveSwitch_twice K (changingSlots r s)) a h

def graphOverlapForward (hrs : r ≤ s) : LeftGraphOverlap K r s →+* RightGraphOverlap K r s :=
  Ideal.Quotient.lift (leftGraphIdeal K r s)
    ((Ideal.Quotient.mk (rightGraphIdeal K r s)).comp
      (ambientProjectiveSwitch K (changingSlots r s)))
    (fun a h => Ideal.Quotient.eq_zero_iff_mem.mpr (flip_preserves_left K r s hrs a h))

def graphOverlapBackward (hrs : r ≤ s) : RightGraphOverlap K r s →+* LeftGraphOverlap K r s :=
  Ideal.Quotient.lift (rightGraphIdeal K r s)
    ((Ideal.Quotient.mk (leftGraphIdeal K r s)).comp
      (ambientProjectiveSwitch K (changingSlots r s)))
    (fun a h => Ideal.Quotient.eq_zero_iff_mem.mpr (flip_preserves_right K r s hrs a h))

variable (hrs : r ≤ s)

theorem graphOverlapForward_mk (a : AmbientOverlap K (changingSlots r s)) :
    graphOverlapForward K r s hrs (Ideal.Quotient.mk (leftGraphIdeal K r s) a) =
      Ideal.Quotient.mk (rightGraphIdeal K r s) (ambientProjectiveSwitch K (changingSlots r s) a) := by
  simp only [graphOverlapForward, Ideal.Quotient.lift_mk, RingHom.comp_apply]
theorem graphOverlapBackward_mk (a : AmbientOverlap K (changingSlots r s)) :
    graphOverlapBackward K r s hrs (Ideal.Quotient.mk (rightGraphIdeal K r s) a) =
      Ideal.Quotient.mk (leftGraphIdeal K r s) (ambientProjectiveSwitch K (changingSlots r s) a) := by
  simp only [graphOverlapBackward, Ideal.Quotient.lift_mk, RingHom.comp_apply]

theorem graphOverlapForward_after_Backward :
    (graphOverlapForward K r s hrs).comp (graphOverlapBackward K r s hrs) =
      RingHom.id (RightGraphOverlap K r s) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change graphOverlapForward K r s hrs
    (graphOverlapBackward K r s hrs ((Ideal.Quotient.mk (rightGraphIdeal K r s)) a)) =
      (Ideal.Quotient.mk (rightGraphIdeal K r s)) a
  rw [graphOverlapBackward_mk, graphOverlapForward_mk]
  exact congrArg (Ideal.Quotient.mk (rightGraphIdeal K r s))
    (DFunLike.congr_fun (ambientProjectiveSwitch_twice K (changingSlots r s)) a)

theorem graphOverlapBackward_after_Forward :
    (graphOverlapBackward K r s hrs).comp (graphOverlapForward K r s hrs) =
      RingHom.id (LeftGraphOverlap K r s) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change graphOverlapBackward K r s hrs
    (graphOverlapForward K r s hrs ((Ideal.Quotient.mk (leftGraphIdeal K r s)) a)) =
      (Ideal.Quotient.mk (leftGraphIdeal K r s)) a
  rw [graphOverlapForward_mk, graphOverlapBackward_mk]
  exact congrArg (Ideal.Quotient.mk (leftGraphIdeal K r s))
    (DFunLike.congr_fun (ambientProjectiveSwitch_twice K (changingSlots r s)) a)

def originalGraphOverlapTransition (hrs : r ≤ s) : LeftGraphOverlap K r s ≃+* RightGraphOverlap K r s :=
  RingEquiv.ofRingHom (graphOverlapForward K r s hrs) (graphOverlapBackward K r s hrs)
    (graphOverlapForward_after_Backward K r s hrs) (graphOverlapBackward_after_Forward K r s hrs)

private def ambientOverlapOldBase : OldVChart K →+* AmbientOverlap K (changingSlots r s) :=
  (ambientOpen K (changingSlots r s)).comp MvPolynomial.C
def leftGraphOldBase : OldVChart K →+* LeftGraphOverlap K r s :=
  (Ideal.Quotient.mk (leftGraphIdeal K r s)).comp (ambientOverlapOldBase K r s)
def rightGraphOldBase : OldVChart K →+* RightGraphOverlap K r s :=
  (Ideal.Quotient.mk (rightGraphIdeal K r s)).comp (ambientOverlapOldBase K r s)

theorem originalGraphOverlapTransition_old :
    (originalGraphOverlapTransition K r s hrs).toRingHom.comp (leftGraphOldBase K r s) =
      rightGraphOldBase K r s := by
  apply RingHom.ext
  intro a
  change graphOverlapForward K r s hrs
    ((Ideal.Quotient.mk (leftGraphIdeal K r s))
      (ambientOpen K (changingSlots r s) (MvPolynomial.C a))) =
    (Ideal.Quotient.mk (rightGraphIdeal K r s)) (ambientOpen K (changingSlots r s) (MvPolynomial.C a))
  rw [graphOverlapForward_mk, ambientProjectiveSwitch_C]

#print axioms graphOverlapForward_mk
#print axioms graphOverlapBackward_mk
#print axioms graphOverlapForward_after_Backward
#print axioms graphOverlapBackward_after_Forward
#print axioms originalGraphOverlapTransition
#print axioms originalGraphOverlapTransition_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
