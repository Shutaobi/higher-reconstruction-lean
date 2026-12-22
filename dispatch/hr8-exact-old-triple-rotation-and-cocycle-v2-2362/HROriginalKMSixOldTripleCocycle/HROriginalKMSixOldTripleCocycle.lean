import HROriginalKMSixOldTripleRotate
import HROriginalKMSecondSixthGlue

/-! The actual triple rotation is over the original glued six-chart
scheme. Therefore its cycle is identity by the real open chart mono.
The associated ring relations and ordered refinement factors are
available for the two actual base-change functors. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixOldTripleCocycle

open HROriginalKMSixProductTriples HROriginalKMSixPairSwapRing HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMSixChartActualPrincipalRings HROriginalKMSixArcPairPrincipal HROriginalKMPrincipalRingScheme
open HROriginalKMProductPrincipalOpen HROriginalKMSixOldTripleRotate HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (a b d : Option (Fin 5))

def originalSixTripleMainRing : originalSixChartRing K a →+* originalSixTripleProductRing K a b d :=
  algebraMap (originalSixChartRing K a) (originalSixTripleProductRing K a b d)

theorem originalSixTripleFstRead :
    (originalSixTripleFstRing K a b d).comp (originalSixPairFstRing K a b).hom =
      originalSixTripleMainRing K a b d :=
  namedLeftToProduct_reads (originalSixPairFstDen K a b) (originalSixPairFstDen K a d)
    (originalSixPairFstRing K a b).hom (originalSixPairFstPrincipalEquiv K a b)
    (RingHom.ext (originalSixPairFstPrincipalEquiv_reads K a b))

theorem originalSixTripleSndRead :
    (originalSixTripleSndRing K a b d).comp (originalSixPairFstRing K a d).hom =
      originalSixTripleMainRing K a b d :=
  namedRightToProduct_reads (originalSixPairFstDen K a b) (originalSixPairFstDen K a d)
    (originalSixPairFstRing K a d).hom (originalSixPairFstPrincipalEquiv K a d)
    (RingHom.ext (originalSixPairFstPrincipalEquiv_reads K a d))

def originalSixTripleIncl :
    Spec (CommRingCat.of (originalSixTripleProductRing K a b d)) ⟶ literalSixChartScheme K :=
  exactSpecMap (originalSixTripleMainRing K a b d) ≫ originalSixChartOpen K a

theorem originalSixTripleIncl_open : IsOpenImmersion (originalSixTripleIncl K a b d) := by
  have h : IsOpenImmersion (originalSixChartOpen K a) := by
    cases a with
    | none => exact literalSixChartIncl_open K none
    | some i => exact literalSixChartIncl_open K (some i)
  letI := h
  letI : IsOpenImmersion (exactSpecMap (originalSixTripleMainRing K a b d)) :=
    exactPrincipalSpec_open (originalSixPairFstDen K a b * originalSixPairFstDen K a d)
  exact inferInstanceAs (IsOpenImmersion
    (exactSpecMap (originalSixTripleMainRing K a b d) ≫ originalSixChartOpen K a))

theorem originalSixTripleRotateSpec_reads :
    exactSpecMap (originalSixTripleRotateRing K a b d) ≫ exactSpecMap (originalSixTripleMainRing K b d a) =
      exactSpecMap (originalSixTripleMiddleRead K a b d) := by
  have h : (originalSixTripleRotateRing K a b d).comp (originalSixTripleMainRing K b d a) =
      originalSixTripleMiddleRead K a b d :=
    RingHom.ext (originalSixTripleRotateRing_read K a b d)
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem originalSixTripleRotateSpec_over :
    exactSpecMap (originalSixTripleRotateRing K a b d) ≫ originalSixTripleIncl K b d a =
      originalSixTripleIncl K a b d := by
  rw [originalSixTripleIncl, ← Category.assoc, originalSixTripleRotateSpec_reads,
    originalSixTripleMiddleOld_agree, ← Category.assoc, originalSixTripleIncl]
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, originalSixTripleFstRead]

theorem originalSixTripleRotateSpec_factors :
    exactSpecMap (originalSixTripleRotateRing K a b d) ≫ exactSpecMap (originalSixTripleSndRing K b d a) =
      originalSixTripleReversedPair K a b d := by
  let v := exactSpecMap (originalSixPairFstRing K b a).hom
  letI : IsOpenImmersion v := exactSpec_principalOpen _ _ (originalSixPairFstPrincipalEquiv K b a)
    (RingHom.ext (originalSixPairFstPrincipalEquiv_reads K b a))
  apply (cancel_mono v).mp
  have h : exactSpecMap (originalSixTripleSndRing K b d a) ≫ v =
      exactSpecMap (originalSixTripleMainRing K b d a) := by
    simp only [v, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, originalSixTripleSndRead]
  calc
    _ = exactSpecMap (originalSixTripleRotateRing K a b d) ≫ exactSpecMap (originalSixTripleMainRing K b d a) := by
      rw [Category.assoc, h]
    _ = exactSpecMap (originalSixTripleMiddleRead K a b d) := originalSixTripleRotateSpec_reads K a b d
    _ = _ := (originalSixTripleReversedPair_read K a b d).symm

theorem originalSixTripleRotateSpec_cocycle :
    exactSpecMap (originalSixTripleRotateRing K a b d) ≫ exactSpecMap (originalSixTripleRotateRing K b d a) ≫
      exactSpecMap (originalSixTripleRotateRing K d a b) = 𝟙 _ := by
  letI := originalSixTripleIncl_open K a b d
  apply (cancel_mono (originalSixTripleIncl K a b d)).mp
  simp only [Category.assoc, originalSixTripleRotateSpec_over, Category.id_comp]

private theorem literalSpec_injective {X Y : CommRingCat.{u}} {f g : X ⟶ Y}
    (h : Spec.map f = Spec.map g) : f = g := by
  apply (cancel_mono (Scheme.ΓSpecIso Y).inv).mp
  rw [Scheme.ΓSpecIso_inv_naturality, Scheme.ΓSpecIso_inv_naturality, h]

theorem originalSixTripleRotateRing_cocycle :
    (originalSixTripleRotateRing K a b d).comp
        ((originalSixTripleRotateRing K b d a).comp (originalSixTripleRotateRing K d a b)) = RingHom.id _ := by
  have h : Spec.map (CommRingCat.ofHom ((originalSixTripleRotateRing K a b d).comp
      ((originalSixTripleRotateRing K b d a).comp (originalSixTripleRotateRing K d a b)))) =
      Spec.map (CommRingCat.ofHom (RingHom.id (originalSixTripleProductRing K a b d))) := by
    simp only [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_id, Spec.map_id]
    exact originalSixTripleRotateSpec_cocycle K a b d
  exact congrArg (fun v => v.hom) (literalSpec_injective h)

theorem originalSixTripleRotateRing_factors :
    (originalSixTripleRotateRing K a b d).comp (originalSixTripleSndRing K b d a) =
      (originalSixTripleFstRing K a b d).comp (originalSixPairSwapRing K a b).hom := by
  have h : Spec.map (CommRingCat.ofHom ((originalSixTripleRotateRing K a b d).comp
      (originalSixTripleSndRing K b d a))) =
      Spec.map (CommRingCat.ofHom ((originalSixTripleFstRing K a b d).comp (originalSixPairSwapRing K a b).hom)) := by
    simp only [CommRingCat.ofHom_comp, Spec.map_comp]
    exact originalSixTripleRotateSpec_factors K a b d
  exact congrArg (fun v => v.hom) (literalSpec_injective h)

def originalSixTripleSurface : HROriginalWireBase.Surface K →+* originalSixTripleProductRing K a b d :=
  (originalSixTripleMainRing K a b d).comp (originalSixSurfaceWhole K a)

theorem originalSixTripleRotate_over_surface :
    (originalSixTripleRotateRing K a b d).comp (originalSixTripleSurface K b d a) = originalSixTripleSurface K a b d := by
  have h : (originalSixPairSndRing K a b).hom.comp (originalSixSurfaceWhole K b) =
      (originalSixPairFstRing K a b).hom.comp (originalSixSurfaceWhole K a) :=
    (congrArg (fun v => v.hom) (originalSixPairRing_same_surface K a b)).symm
  apply RingHom.ext
  intro x
  change originalSixTripleRotateRing K a b d (originalSixTripleMainRing K b d a (originalSixSurfaceWhole K b x)) =
    originalSixTripleMainRing K a b d (originalSixSurfaceWhole K a x)
  rw [originalSixTripleMainRing, originalSixTripleRotateRing_read]
  change originalSixTripleFstRing K a b d ((originalSixPairSndRing K a b).hom (originalSixSurfaceWhole K b x)) = _
  have hx : (originalSixPairSndRing K a b).hom (originalSixSurfaceWhole K b x) =
      (originalSixPairFstRing K a b).hom (originalSixSurfaceWhole K a x) := DFunLike.congr_fun h x
  rw [hx]
  exact DFunLike.congr_fun (originalSixTripleFstRead K a b d) (originalSixSurfaceWhole K a x)

#print axioms originalSixTripleIncl_open
#print axioms originalSixTripleRotateSpec_factors
#print axioms originalSixTripleRotateSpec_cocycle
#print axioms originalSixTripleRotateRing_cocycle
#print axioms originalSixTripleRotateRing_factors
#print axioms originalSixTripleRotate_over_surface

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixOldTripleCocycle
