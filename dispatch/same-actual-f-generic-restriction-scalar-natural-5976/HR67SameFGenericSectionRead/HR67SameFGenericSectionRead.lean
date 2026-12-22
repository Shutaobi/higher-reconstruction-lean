import HigherReconstruction.HR67SameFCanonicalFrame

/-! The actual generic restriction of the global structure sections of
the same contraction. The given point is required to lie over the
literal fraction-ring map of the target. No proper-mapping finiteness,
geometric injectivity, or canonical vanishing is supplied here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)

def nativeSameFGlobalStructureAlgebra : Algebra R (chartRing (⊤ : X.Opens)) :=
  (nativeActualOpenBaseScalar (nativeActualContractionGammaHom f) (⊤ : X.Opens)).toAlgebra

theorem nativeSameFGlobalStructureTopScalar (r : R) :
    nativeActualOpenBaseScalar (nativeActualContractionGammaHom f) (⊤ : X.Opens) r =
      nativeActualContractionGammaHom f r := by
  let W : X.Opens := ⊤
  let a := nativeActualContractionGammaHom f
  have hid : (homOfLE (le_top : W ≤ ⊤)).op = 𝟙 (op (⊤ : X.Opens)) := Subsingleton.elim _ _
  change (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom (a r) = a r
  simpa only [Functor.map_id] using
    (congrArg (fun k : op (⊤ : X.Opens) ⟶ op W => (X.presheaf.map k).hom (a r)) hid)

theorem nativeSameFGlobalStructureScalar_read (r : R) :
    letI : Algebra R (chartRing (⊤ : X.Opens)) := nativeSameFGlobalStructureAlgebra f
    algebraMap R (chartRing (⊤ : X.Opens)) r = nativeActualContractionGammaHom f r :=
  nativeSameFGlobalStructureTopScalar f r

variable [IsDomain R]
local notation "S" => CommRingCat.of (FractionRing R)
variable (η : Spec S ⟶ X)

def nativeSameFGenericSectionRingHom : chartRing (⊤ : X.Opens) →+* FractionRing R :=
  (η.appTop ≫ (Scheme.ΓSpecIso S).hom).hom

theorem nativeSameFGenericSection_ring_reads
    (hη : η ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))))
    (r : R) :
    nativeSameFGenericSectionRingHom (R := R) η (nativeActualContractionGammaHom f r) =
      algebraMap R (FractionRing R) r := by
  let a : R ⟶ S := CommRingCat.ofHom (algebraMap R (FractionRing R))
  have h :
      ((Scheme.ΓSpecIso R).inv ≫ f.appTop) ≫ η.appTop = a ≫ (Scheme.ΓSpecIso S).inv := by
    calc
      _ = (Scheme.ΓSpecIso R).inv ≫ (η ≫ f).appTop := by
        rw [Category.assoc, Scheme.comp_appTop]
      _ = (Scheme.ΓSpecIso R).inv ≫ (Spec.map a).appTop :=
        congrArg (fun j : Spec S ⟶ Spec R => (Scheme.ΓSpecIso R).inv ≫ j.appTop) hη
      _ = _ := Scheme.ΓSpecIso_inv_naturality a
  have g : ((Scheme.ΓSpecIso R).inv ≫ f.appTop) ≫ (η.appTop ≫ (Scheme.ΓSpecIso S).hom) = a := by
    rw [← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun q : R ⟶ S => q.hom r) g

def nativeSameFGenericSectionRead
    (hη : η ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))) :
    letI : Algebra R (chartRing (⊤ : X.Opens)) := nativeSameFGlobalStructureAlgebra f
    chartRing (⊤ : X.Opens) →ₐ[R] FractionRing R := by
  letI : Algebra R (chartRing (⊤ : X.Opens)) := nativeSameFGlobalStructureAlgebra f
  refine { toRingHom := nativeSameFGenericSectionRingHom (R := R) η
           commutes' := ?_ }
  intro r
  change nativeSameFGenericSectionRingHom (R := R) η
    (algebraMap R (chartRing (⊤ : X.Opens)) r) = algebraMap R (FractionRing R) r
  rw [nativeSameFGlobalStructureScalar_read f r]
  exact nativeSameFGenericSection_ring_reads f η hη r

theorem nativeSameFGenericSectionRead_apply
    (hη : η ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))))
    (x : chartRing (⊤ : X.Opens)) :
    nativeSameFGenericSectionRead f η hη x = (Scheme.ΓSpecIso S).hom.hom (η.appTop.hom x) := rfl

/-- The geometric condition is exactly injectivity of the actual
pullback on global sections along the given generic point. -/
theorem nativeSameFGenericSectionRead_injective_iff
    (hη : η ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))) :
    Function.Injective (nativeSameFGenericSectionRead f η hη) ↔
      Function.Injective η.appTop.hom := by
  let E := (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv
  change Function.Injective (fun x : chartRing (⊤ : X.Opens) => E (η.appTop.hom x)) ↔
    Function.Injective η.appTop.hom
  constructor
  · intro h x y hxy
    exact h (congrArg E hxy)
  · intro h x y hxy
    exact h (E.injective hxy)

#print axioms nativeSameFGlobalStructureScalar_read
#print axioms nativeSameFGenericSection_ring_reads
#print axioms nativeSameFGenericSectionRead_apply
#print axioms nativeSameFGenericSectionRead_injective_iff
end HigherReconstruction.D5ActualAffine
end
