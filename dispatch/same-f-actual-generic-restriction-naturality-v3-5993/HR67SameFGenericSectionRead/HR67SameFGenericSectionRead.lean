import HigherReconstruction.HR67SameFCanonicalFrame

/-! The actual generic restriction of global structure sections for the
same contraction. The Gamma carrier is the original bundled commutative
ring, not its forgotten RingCat carrier during elaboration. No geometric
injectivity or proper-mapping finiteness is asserted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}}

abbrev NativeSameFGlobalSectionRing (X : Scheme.{u}) : CommRingCat.{u} :=
  X.presheaf.obj (op (⊤ : X.Opens))

def nativeSameFGlobalStructureAlgebra (f : X ⟶ Spec R) :
    Algebra R (NativeSameFGlobalSectionRing X) := by
  let a : R →+* NativeSameFGlobalSectionRing X := nativeActualContractionGammaHom f
  exact a.toAlgebra

theorem nativeSameFGlobalStructureTopScalar (f : X ⟶ Spec R) (r : R) :
    nativeActualOpenBaseScalar (nativeActualContractionGammaHom f) (⊤ : X.Opens) r =
      nativeActualContractionGammaHom f r := by
  let W : X.Opens := ⊤
  let i : op W ⟶ op W := (homOfLE (le_top : W ≤ (⊤ : X.Opens))).op
  let a : R →+* NativeSameFGlobalSectionRing X := nativeActualContractionGammaHom f
  have hi : i = 𝟙 (op W) := Subsingleton.elim _ _
  have hm : X.presheaf.map i = 𝟙 (NativeSameFGlobalSectionRing X) :=
    (congrArg (fun k : op W ⟶ op W => X.presheaf.map k) hi).trans (X.presheaf.map_id (op W))
  change (X.presheaf.map i).hom (a r) = a r
  exact congrArg
    (fun k : NativeSameFGlobalSectionRing X ⟶ NativeSameFGlobalSectionRing X => k.hom (a r)) hm

theorem nativeSameFGlobalStructureScalar_read (f : X ⟶ Spec R) (r : R) :
    letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    algebraMap R (NativeSameFGlobalSectionRing X) r = nativeActualContractionGammaHom f r := rfl

abbrev NativeSameFFractionRing (R : CommRingCat.{u}) : CommRingCat.{u} :=
  CommRingCat.of (FractionRing (R : Type u))

def nativeSameFFractionMap (R : CommRingCat.{u}) : R ⟶ NativeSameFFractionRing R :=
  CommRingCat.ofHom (algebraMap (R : Type u) (FractionRing (R : Type u)))

def nativeSameFGenericSectionRingHom (η : Spec (NativeSameFFractionRing R) ⟶ X) :
    NativeSameFGlobalSectionRing X →+* NativeSameFFractionRing R := by
  let h : NativeSameFGlobalSectionRing X ⟶ NativeSameFFractionRing R :=
    η.appTop ≫ (Scheme.ΓSpecIso (NativeSameFFractionRing R)).hom
  exact h.hom

theorem nativeSameFGenericSection_ring_reads (f : X ⟶ Spec R)
    (η : Spec (NativeSameFFractionRing R) ⟶ X)
    (hη : η ≫ f = Spec.map (nativeSameFFractionMap R)) (r : R) :
    nativeSameFGenericSectionRingHom (R := R) η (nativeActualContractionGammaHom f r) =
      algebraMap (R : Type u) (FractionRing (R : Type u)) r := by
  let S := NativeSameFFractionRing R
  let a : R ⟶ S := nativeSameFFractionMap R
  have h₀ : f.appTop ≫ η.appTop = (Spec.map a).appTop := by
    calc
      _ = (η ≫ f).appTop := (Scheme.comp_appTop η f).symm
      _ = _ := congrArg (fun g : Spec S ⟶ Spec R => g.appTop) hη
  have h : ((Scheme.ΓSpecIso R).inv ≫ f.appTop) ≫ η.appTop = a ≫ (Scheme.ΓSpecIso S).inv := by
    calc
      _ = (Scheme.ΓSpecIso R).inv ≫ (f.appTop ≫ η.appTop) := Category.assoc _ _ _
      _ = (Scheme.ΓSpecIso R).inv ≫ (Spec.map a).appTop := by rw [h₀]
      _ = _ := (Scheme.ΓSpecIso_inv_naturality a).symm
  have g : ((Scheme.ΓSpecIso R).inv ≫ f.appTop) ≫ (η.appTop ≫ (Scheme.ΓSpecIso S).hom) = a := by
    rw [← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (((Scheme.ΓSpecIso R).inv ≫ f.appTop) ≫ (η.appTop ≫ (Scheme.ΓSpecIso S).hom)).hom r = a.hom r
  exact congrArg (fun q : R ⟶ S => q.hom r) g

def nativeSameFGenericSectionRead (f : X ⟶ Spec R)
    (η : Spec (NativeSameFFractionRing R) ⟶ X)
    (hη : η ≫ f = Spec.map (nativeSameFFractionMap R)) :
    letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    NativeSameFGlobalSectionRing X →ₐ[R] FractionRing (R : Type u) := by
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  refine { toRingHom := nativeSameFGenericSectionRingHom (R := R) η
           commutes' := fun r => nativeSameFGenericSection_ring_reads f η hη r }

theorem nativeSameFGenericSectionRead_apply (f : X ⟶ Spec R)
    (η : Spec (NativeSameFFractionRing R) ⟶ X)
    (hη : η ≫ f = Spec.map (nativeSameFFractionMap R))
    (x : NativeSameFGlobalSectionRing X) :
    nativeSameFGenericSectionRead f η hη x =
      (Scheme.ΓSpecIso (NativeSameFFractionRing R)).hom.hom (η.appTop.hom x) := rfl

/-- This identifies the geometric injectivity still required, rather
than replacing it by a choice of abstract embedding. -/
theorem nativeSameFGenericSectionRead_injective_iff (f : X ⟶ Spec R)
    (η : Spec (NativeSameFFractionRing R) ⟶ X)
    (hη : η ≫ f = Spec.map (nativeSameFFractionMap R)) :
    Function.Injective (nativeSameFGenericSectionRead f η hη) ↔
      Function.Injective η.appTop.hom := by
  let e : NativeSameFGlobalSectionRing (Spec (NativeSameFFractionRing R)) ≃+*
      NativeSameFFractionRing R := (Scheme.ΓSpecIso (NativeSameFFractionRing R)).commRingCatIsoToRingEquiv
  change Function.Injective (fun x : NativeSameFGlobalSectionRing X => e (η.appTop.hom x)) ↔
    Function.Injective η.appTop.hom
  constructor
  · intro h x y hxy
    exact h (congrArg e hxy)
  · intro h x y hxy
    exact h (e.injective hxy)

#print axioms nativeSameFGlobalStructureTopScalar
#print axioms nativeSameFGlobalStructureScalar_read
#print axioms nativeSameFGenericSection_ring_reads
#print axioms nativeSameFGenericSectionRead_apply
#print axioms nativeSameFGenericSectionRead_injective_iff
end HigherReconstruction.D5ActualAffine
end
