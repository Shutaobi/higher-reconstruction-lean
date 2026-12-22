import HigherReconstruction.DiagonalBRTVBoundedNativeCone31
import HigherReconstruction.DiagonalBRTVNativePerfectPullback31
import HigherReconstruction.DiagonalAcyclic

/-! The second ordinary localization of the *same* first-derived model
at the images of chain maps whose literal bounded cone is perfect.

The generating family and the strict lift are implemented here. The
separate comparison to the Verdier class of all derived perfect-cone
maps needs a roof normal form and the preservation of these cone triangles.
No statement about a different enhancement, or its H⁰ classes, is assumed. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain Quasi)

universe u v w
variable {R : Type u} [CommRing R]

/-- The exact cone of a native chain arrow; no replacement of its source. -/
def chainCone31 {A B : BoundedCoh R} (f : A ⟶ B) : BoundedCoh R :=
  NativeCone31.cone (ofChain (A:=A) (B:=B) f).val (ofChain (A:=A) (B:=B) f).property

theorem chainCone31_cochain {A B : BoundedCoh R} (f : A ⟶ B) :
    (chainCone31 f).cochain =
      DiagonalTriangle.mappingCone (show Chain A.cochain B.cochain from f) := rfl

theorem chainCone31_acyclic_iff {A B : BoundedCoh R} (f : A ⟶ B) :
    DiagonalEnriched.Acyclic (chainCone31 f).cochain ↔ (quasiIso R) f := by
  rw [chainCone31_cochain]
  exact DiagonalEnriched.acyclic_iff_cone (show Chain A.cochain B.cochain from f)

def perfectCone31 (R : Type u) [CommRing R] : MorphismProperty (BoundedCoh R) :=
  fun _ _ f => nativePerfectK31 R (chainCone31 f)

/-- Image up to arrow isomorphism in the already localized category. -/
def perfectConeDerived31 (R : Type u) [CommRing R] : MorphismProperty (FirstDerived R) :=
  (perfectCone31 R).map (qAc R)

abbrev SecondDerived31 (R : Type u) [CommRing R] := (perfectConeDerived31 R).Localization
abbrev qPerf31 (R : Type u) [CommRing R] : FirstDerived R ⥤ SecondDerived31 R :=
  (perfectConeDerived31 R).Q

theorem qPerf31_inverts_native {A B : BoundedCoh R} (f : A ⟶ B)
    (hf : (perfectCone31 R) f) : IsIso (((qPerf31 R).map ((qAc R).map f))) :=
  (perfectConeDerived31 R).Q_inverts ((qAc R).map f)
    ((perfectCone31 R).map_mem_map (qAc R) f hf)

variable {D : Type v} [Category.{w} D]

/-- Ordinary factorization given the computed generator inversion, not an
identification with a specific target formula. -/
def qPerfLift31 (G : FirstDerived R ⥤ D) (hG : (perfectCone31 R).IsInvertedBy (qAc R ⋙ G)) :
    SecondDerived31 R ⥤ D :=
  Localization.Construction.lift G
    ((MorphismProperty.IsInvertedBy.map_iff (perfectCone31 R) (qAc R) G).2 hG)

theorem qPerf_lift_fac31 (G : FirstDerived R ⥤ D)
    (hG : (perfectCone31 R).IsInvertedBy (qAc R ⋙ G)) :
    qPerf31 R ⋙ qPerfLift31 G hG = G :=
  Localization.Construction.fac G
    ((MorphismProperty.IsInvertedBy.map_iff (perfectCone31 R) (qAc R) G).2 hG)

theorem qPerf_lift_map31 (G : FirstDerived R ⥤ D)
    (hG : (perfectCone31 R).IsInvertedBy (qAc R ⋙ G)) {X Y : FirstDerived R} (f : X ⟶ Y) :
    (qPerfLift31 G hG).map ((qPerf31 R).map f) = G.map f :=
  eq_of_heq (Functor.hcongr_hom (qPerf_lift_fac31 G hG) f)

#print axioms chainCone31_cochain
#print axioms chainCone31_acyclic_iff
#print axioms qPerf31_inverts_native
#print axioms qPerf_lift_fac31
#print axioms qPerf_lift_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
