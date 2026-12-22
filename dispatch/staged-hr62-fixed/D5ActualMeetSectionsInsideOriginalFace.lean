import D5ActualOriginalCechCoefficientSheaf

/-! Inside one original face, its actual meet coefficient restricts to
the same sections of T, with the original scalar and restriction.
This is an ordinary one-window identification, not a derived pullback. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualMeetSectionsIncl (W V : X.Opens) (T : X.Modules) :
    chartSections V T →ₗ[chartRing V] chartSections V (nativeActualMeetCoefficientSheaf W T) :=
  nativeActualSectionsRestriction V (V ⊓ W) inf_le_left T

theorem nativeActualMeetSectionsIncl_natural (W U V : X.Opens) (h : V ≤ U)
    (T : X.Modules) (x : chartSections U T) :
    nativeActualMeetSectionsIncl W V T (nativeActualSectionsRestriction U V h T x) =
      nativeActualSectionsRestriction U V h (nativeActualMeetCoefficientSheaf W T)
        (nativeActualMeetSectionsIncl W U T x) := by
  let F := T.val.presheaf
  let a : op U ⟶ op V := (homOfLE h).op
  let jU : op U ⟶ op (U ⊓ W) := (homOfLE (inf_le_left : U ⊓ W ≤ U)).op
  let jV : op V ⟶ op (V ⊓ W) := (homOfLE (inf_le_left : V ⊓ W ≤ V)).op
  let b : op (U ⊓ W) ⟶ op (V ⊓ W) := ((nativeActualMeetOpenFunctor W).op.map a)
  change F.map jV (F.map a x) = F.map b (F.map jU x)
  have same : a ≫ jV = jU ≫ b := Subsingleton.elim _ _
  let read (f : F.obj (op U) ⟶ F.obj (op (V ⊓ W))) := f x
  exact (congrArg read (F.map_comp a jV)).symm.trans
    ((congrArg (fun f : op U ⟶ op (V ⊓ W) => F.map f x) same).trans
      (congrArg read (F.map_comp jU b)))

def nativeActualMeetSectionsInsideEquiv (W V : X.Opens) (h : V ≤ W) (T : X.Modules) :
    chartSections V T ≃ₗ[chartRing V] chartSections V (nativeActualMeetCoefficientSheaf W T) := by
  let r := nativeActualMeetSectionsIncl W V T
  let F := T.val.presheaf
  let a : op V ≅ op (V ⊓ W) := eqToIso (congrArg op (inf_eq_left.mpr h).symm)
  let e := F.mapIso a
  have read (x : chartSections V T) : r x = e.hom x := by
    let f : op V ⟶ op (V ⊓ W) := (homOfLE (inf_le_left : V ⊓ W ≤ V)).op
    change F.map f x = F.map a.hom x
    exact congrArg (fun k : op V ⟶ op (V ⊓ W) => F.map k x) (Subsingleton.elim _ _)
  let back : chartSections V (nativeActualMeetCoefficientSheaf W T) → chartSections V T :=
    fun y => e.inv y
  have left : Function.LeftInverse back r := by
    intro x
    calc
      back (r x) = e.inv (e.hom x) := congrArg back (read x)
      _ = (e.hom ≫ e.inv) x := rfl
      _ = x := congrArg (fun k : F.obj (op V) ⟶ F.obj (op V) => k x) e.hom_inv_id
  have right : Function.RightInverse back r := by
    intro y
    calc
      r (back y) = e.hom (e.inv y) := read (back y)
      _ = (e.inv ≫ e.hom) y := rfl
      _ = y := congrArg (fun k : F.obj (op (V ⊓ W)) ⟶ F.obj (op (V ⊓ W)) => k y) e.inv_hom_id
  exact LinearEquiv.ofBijective r ⟨left.injective, right.surjective⟩

theorem nativeActualMeetSectionsInsideEquiv_apply (W V : X.Opens) (h : V ≤ W)
    (T : X.Modules) (x : chartSections V T) :
    nativeActualMeetSectionsInsideEquiv W V h T x = nativeActualMeetSectionsIncl W V T x :=
  rfl

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

def nativeD5OriginalCechInsideFaceSectionsEquiv (K : Type u) [Field K] [CharZero K]
    (T : (literalSixChartScheme K).Modules) {s t : Finset (Fin 6)} (h : s ⊆ t) :
    chartSections (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) t) T
      ≃ₗ[chartRing (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) t)]
    chartSections (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) t)
      (nativeD5OriginalCechCoefficientSheaf K T s) :=
  nativeActualMeetSectionsInsideEquiv _ _ (nativeAtlasFiniteIntersection_subset _ h) T

#print axioms nativeActualMeetSectionsIncl_natural
#print axioms nativeActualMeetSectionsInsideEquiv_apply
#print axioms nativeD5OriginalCechInsideFaceSectionsEquiv
end HigherReconstruction.D5ActualAffine
end
