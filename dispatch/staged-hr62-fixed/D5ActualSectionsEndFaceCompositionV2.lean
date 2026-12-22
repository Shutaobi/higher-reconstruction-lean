import D5ActualSectionsEndQCLocalization

/-! Actual endomorphism restrictions are strictly composable because
both routes read the same original section restriction. The module
scalars come from one global base homomorphism and the actual O faces. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualEndLocalization_comp
    (U V W : X.Opens) (hVU : V ≤ U) (hWV : W ≤ V) (T : X.Modules)
    (S₁ S₂ : Submonoid (chartRing U)) (S₃ : Submonoid (chartRing V))
    (UV : NativeActualEndLocalization U V hVU T S₁)
    (VW : NativeActualEndLocalization V W hWV T S₃)
    (UW : NativeActualEndLocalization U W (hWV.trans hVU) T S₂)
    (UWring : NativeActualRingLocalizes U W (hWV.trans hVU) S₂)
    (UWmod : NativeActualModuleLocalizes U W (hWV.trans hVU) T S₂)
    (f : NativeActualEndOnOpen T U) :
    VW.map (UV.map f) = UW.map f := by
  obtain ⟨g, _, unique⟩ := nativeActualSectionEnd_existsUnique_on_localizedOpen
    U W (hWV.trans hVU) T S₂ UWring UWmod f
  refine (unique _ ?_).trans ((unique _ (UW.reads f)).symm)
  intro x
  let rUV := nativeActualSectionsRestriction U V hVU T
  let rVW := nativeActualSectionsRestriction V W hWV T
  let rUW := nativeActualSectionsRestriction U W (hWV.trans hVU) T
  have read (z : chartSections U T) : rUW z = rVW (rUV z) :=
    nativeActualSectionsRestriction_comp_apply U V W hVU hWV T z
  calc
    VW.map (UV.map f) (rUW x) = VW.map (UV.map f) (rVW (rUV x)) :=
      congrArg (fun z : chartSections W T => VW.map (UV.map f) z) (read x)
    _ = rVW (UV.map f (rUV x)) := VW.reads (UV.map f) (rUV x)
    _ = rVW (rUV (f x)) := congrArg (fun z : chartSections V T => rVW z) (UV.reads f x)
    _ = rUW (f x) := (read (f x)).symm

variable {B : Type u} [CommRing B]

def nativeActualOpenBaseScalar (a : B →+* chartRing (⊤ : X.Opens)) (U : X.Opens) :
    B →+* chartRing U :=
  (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp a

theorem nativeActualOpenBaseScalar_face (a : B →+* chartRing (⊤ : X.Opens))
    (U W : X.Opens) (h : W ≤ U) (b : B) :
    (X.presheaf.map (homOfLE h).op).hom (nativeActualOpenBaseScalar a U b) =
      nativeActualOpenBaseScalar a W b := by
  let i : op (⊤ : X.Opens) ⟶ op U := (homOfLE (le_top : U ≤ ⊤)).op
  let j : op U ⟶ op W := (homOfLE h).op
  have hcomp : i ≫ j = (homOfLE (le_top : W ≤ ⊤)).op := Subsingleton.elim _ _
  have hc := congrArg (fun k : X.presheaf.obj (op (⊤ : X.Opens)) ⟶ X.presheaf.obj (op W) => k (a b))
    (X.presheaf.map_comp i j)
  rw [hcomp] at hc
  exact hc.symm

def nativeActualEndOnOpenBaseModule (a : B →+* chartRing (⊤ : X.Opens))
    (U : X.Opens) (T : X.Modules) : Module B (NativeActualEndOnOpen T U) :=
  Module.compHom (NativeActualEndOnOpen T U) (nativeActualOpenBaseScalar a U)

def nativeActualEndLocalization_baseLinear (a : B →+* chartRing (⊤ : X.Opens))
    (U W : X.Opens) (h : W ≤ U) (T : X.Modules)
    {S : Submonoid (chartRing U)} (r : NativeActualEndLocalization U W h T S) :
    letI : Module B (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseModule a U T
    letI : Module B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseModule a W T
    NativeActualEndOnOpen T U →ₗ[B] NativeActualEndOnOpen T W := by
  letI : Module B (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseModule a U T
  letI : Module B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseModule a W T
  letI : Module (chartRing U) (NativeActualEndOnOpen T W) := nativeActualEndOnOpenModule U W h T
  refine ⟨⟨r.map, fun f g => r.map.map_add f g⟩, ?_⟩
  intro b f
  change r.map (nativeActualOpenBaseScalar a U b • f) = nativeActualOpenBaseScalar a W b • r.map f
  calc
    _ = nativeActualOpenBaseScalar a U b • r.map f := r.map.map_smul _ _
    _ = _ := congrArg (fun y : chartRing W => y • r.map f)
      (nativeActualOpenBaseScalar_face a U W h b)

theorem nativeActualEndLocalization_baseLinear_apply (a : B →+* chartRing (⊤ : X.Opens))
    (U W : X.Opens) (h : W ≤ U) (T : X.Modules)
    {S : Submonoid (chartRing U)} (r : NativeActualEndLocalization U W h T S)
    (f : NativeActualEndOnOpen T U) :
    nativeActualEndLocalization_baseLinear a U W h T r f = r.map f := rfl

#print axioms nativeActualEndLocalization_comp
#print axioms nativeActualOpenBaseScalar_face
#print axioms nativeActualEndLocalization_baseLinear_apply
end HigherReconstruction.D5ActualAffine
end
