import HigherReconstruction.HR67SameFFiniteCechStructureSlotTopIso
import HigherReconstruction.HR67SameFCanonicalCechFrame

/-! The original top-section isomorphism at each actual Čech slot
is R-linear for the original f. On its source, the action is
restriction of scalars along the actual f.appTop, then along the
actual open inclusion. The target is precisely the old R-module
used in the original signed section rows. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}
  (f : X ⟶ Spec R) (s : Finset (Fin (nativeSameFFiniteAffineSize X)))

abbrev NativeSameFFiniteCechStructureSlotTopSections (X : Scheme.{u}) [CompactSpace X]
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) : Type u :=
  ↥(chartSections (⊤ : X.Opens) (nativeSameFFiniteCechStructureSlot X s))

def nativeSameFFiniteCechStructureSlotTopModule :
    Module R (NativeSameFFiniteCechStructureSlotTopSections X s) :=
  Module.compHom (NativeSameFFiniteCechStructureSlotTopSections X s)
    (nativeActualContractionGammaHom f)

def nativeSameFFiniteCechStructureSlotTopLinear :
    letI : Module R (NativeSameFFiniteCechStructureSlotTopSections X s) :=
      nativeSameFFiniteCechStructureSlotTopModule f s
    letI : Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s
    NativeSameFFiniteCechStructureSlotTopSections X s →ₗ[R]
      NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  letI : Module R (NativeSameFFiniteCechStructureSlotTopSections X s) :=
    nativeSameFFiniteCechStructureSlotTopModule f s
  letI : Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s
  let A : CommRingCat.{u} := Γ((U : Scheme), U.ι ⁻¹ᵁ (⊤ : X.Opens))
  let B : CommRingCat.{u} := Γ(X, U)
  let g : A →+* B := (nativeSameFFiniteCechStructureSlotTopIso X s).hom.hom
  refine { toFun := g, map_add' := g.map_add, map_smul' := ?_ }
  intro r x
  let y : A := x
  let b : A := (U.ι.app (⊤ : X.Opens)).hom (nativeActualContractionGammaHom f r)
  let c : B := (nativeSameFOpenChartScalarCat f U).hom r
  have h : g b = c := nativeSameFFiniteCechStructureSlotTopIso_base X s f r
  change g (b * y) = c * g y
  exact (g.map_mul b y).trans (congrArg (fun z : B => z * g y) h)

def nativeSameFFiniteCechStructureSlotTopLinearEquiv :
    letI : Module R (NativeSameFFiniteCechStructureSlotTopSections X s) :=
      nativeSameFFiniteCechStructureSlotTopModule f s
    letI : Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s
    NativeSameFFiniteCechStructureSlotTopSections X s ≃ₗ[R]
      NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s := by
  letI : Module R (NativeSameFFiniteCechStructureSlotTopSections X s) :=
    nativeSameFFiniteCechStructureSlotTopModule f s
  letI : Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s
  refine LinearEquiv.ofBijective (nativeSameFFiniteCechStructureSlotTopLinear f s) ?_
  let e := (nativeSameFFiniteCechStructureSlotTopIso X s).commRingCatIsoToRingEquiv
  change Function.Bijective (fun x => e x)
  exact e.bijective

theorem nativeSameFFiniteCechStructureSlotTopLinearEquiv_apply
    (x : NativeSameFFiniteCechStructureSlotTopSections X s) :
    nativeSameFFiniteCechStructureSlotTopLinearEquiv f s x =
      (nativeSameFFiniteCechStructureSlotTopIso X s).hom.hom x :=
  rfl

#print axioms nativeSameFFiniteCechStructureSlotTopModule
#print axioms nativeSameFFiniteCechStructureSlotTopLinearEquiv
#print axioms nativeSameFFiniteCechStructureSlotTopLinearEquiv_apply
end HigherReconstruction.D5ActualAffine
end
