import D5GeoKMLocalizedActualGraphCut

/-! A graph kernel cut restricted to one literal principal open, where
the open ambient has a specified second ring presentation. The
original dense target is held fixed through the comparison. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ActualGraphCut

universe u v w
variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] {T : Type w} [CommRing T]

private theorem representedCut_kernel_map (f : A →+* T) (g : B →+* T) (e : A ≃+* B)
    (h : g.comp e.toRingHom = f) :
    RingHom.ker g = Ideal.map e.toRingHom (RingHom.ker f) := by
  have he : Ideal.comap e.toRingHom (RingHom.ker g) = RingHom.ker f := by
    rw [RingHom.comap_ker, h]
  calc
    _ = Ideal.map e.toRingHom (Ideal.comap e.toRingHom (RingHom.ker g)) :=
      (Ideal.map_comap_of_surjective e.toRingHom e.surjective (RingHom.ker g)).symm
    _ = _ := congrArg (Ideal.map e.toRingHom) he

def representedCut (f : A →+* T) (g : B →+* T) (e : A ≃+* B) (h : g.comp e.toRingHom = f) :
    Cut f ≃+* Cut g :=
  Ideal.quotientEquiv (RingHom.ker f) (RingHom.ker g) e (representedCut_kernel_map f g e h)

theorem representedCut_read (f : A →+* T) (g : B →+* T) (e : A ≃+* B)
    (h : g.comp e.toRingHom = f) (x : A) :
    representedCut f g e h (cutRead f x) = cutRead g (e x) :=
  Ideal.quotientEquiv_mk _ _ _ _ x

def representedPrincipalCut (f : A →+* T) (d : A) (g : B →+* T) (e : Localization.Away d ≃+* B)
    (h : (g.comp e.toRingHom).comp (algebraMap A (Localization.Away d)) = f) : CutAway f d ≃+* Cut g :=
  (localAffineCutEquiv f d (g.comp e.toRingHom) h).symm.trans
    (representedCut (g.comp e.toRingHom) g e rfl)

theorem representedPrincipalCut_read (f : A →+* T) (d : A) (g : B →+* T)
    (e : Localization.Away d ≃+* B)
    (h : (g.comp e.toRingHom).comp (algebraMap A (Localization.Away d)) = f) (x : A) :
    representedPrincipalCut f d g e h (algebraMap (Cut f) (CutAway f d) (cutRead f x)) =
      cutRead g (e (algebraMap A (Localization.Away d) x)) := by
  let G := g.comp e.toRingHom
  let E := localAffineCutEquiv f d G h
  have h' : E (cutRead G (algebraMap A (Localization.Away d) x)) =
      algebraMap (Cut f) (CutAway f d) (cutRead f x) := localAffineCutEquiv_original f d G h x
  change representedCut G g e rfl (E.symm (algebraMap (Cut f) (CutAway f d) (cutRead f x))) =
    cutRead g (e (algebraMap A (Localization.Away d) x))
  rw [← h', RingEquiv.symm_apply_apply]
  exact representedCut_read G g e rfl (algebraMap A (Localization.Away d) x)

#print axioms representedCut_read
#print axioms representedPrincipalCut_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ActualGraphCut
