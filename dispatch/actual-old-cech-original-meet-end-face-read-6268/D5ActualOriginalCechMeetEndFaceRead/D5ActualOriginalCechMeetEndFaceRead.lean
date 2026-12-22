import D5ActualMeetSectionsInsideOriginalFace

/-! An endomorphism of the actual meet coefficient for W has the same
section End reads as T inside W. From one original affine face to a
smaller face, its read is the existing exact localized End map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualMeetInsideEndRead (W V : X.Opens) (h : V ≤ W) (T : X.Modules)
    (f : nativeActualMeetCoefficientSheaf W T ⟶ nativeActualMeetCoefficientSheaf W T) :
    NativeActualEndOnOpen T V :=
  let e := nativeActualMeetSectionsInsideEquiv W V h T
  e.symm.toLinearMap.comp ((evalLinear V (nativeActualMeetCoefficientSheaf W T) f).comp e.toLinearMap)

theorem nativeActualMeetInsideEndRead_eval (W V : X.Opens) (h : V ≤ W) (T : X.Modules)
    (f : nativeActualMeetCoefficientSheaf W T ⟶ nativeActualMeetCoefficientSheaf W T)
    (x : chartSections V T) :
    nativeActualMeetSectionsIncl W V T (nativeActualMeetInsideEndRead W V h T f x) =
      evalLinear V (nativeActualMeetCoefficientSheaf W T) f (nativeActualMeetSectionsIncl W V T x) := by
  let e := nativeActualMeetSectionsInsideEquiv W V h T
  let y := evalLinear V (nativeActualMeetCoefficientSheaf W T) f (e x)
  rw [← nativeActualMeetSectionsInsideEquiv_apply W V h T (nativeActualMeetInsideEndRead W V h T f x),
    ← nativeActualMeetSectionsInsideEquiv_apply W V h T x]
  change e (e.symm y) = y
  exact e.apply_symm_apply y

theorem nativeActualMeetInsideEndRead_natural (W U V : X.Opens) (hU : U ≤ W) (h : V ≤ U)
    (T : X.Modules)
    (f : nativeActualMeetCoefficientSheaf W T ⟶ nativeActualMeetCoefficientSheaf W T)
    (x : chartSections U T) :
    nativeActualMeetInsideEndRead W V (h.trans hU) T f (nativeActualSectionsRestriction U V h T x) =
      nativeActualSectionsRestriction U V h T (nativeActualMeetInsideEndRead W U hU T f x) := by
  let C := nativeActualMeetCoefficientSheaf W T
  let r := nativeActualSectionsRestriction U V h T
  let z := nativeActualSectionsRestriction U V h C
  let eU := nativeActualMeetSectionsIncl W U T
  let eV := nativeActualMeetSectionsIncl W V T
  let fU := nativeActualMeetInsideEndRead W U hU T f
  let fV := nativeActualMeetInsideEndRead W V (h.trans hU) T f
  apply (nativeActualMeetSectionsInsideEquiv W V (h.trans hU) T).injective
  simp only [nativeActualMeetSectionsInsideEquiv_apply]
  change eV (fV (r x)) = eV (r (fU x))
  calc
    _ = evalLinear V C f (eV (r x)) := nativeActualMeetInsideEndRead_eval W V (h.trans hU) T f (r x)
    _ = evalLinear V C f (z (eU x)) :=
      congrArg (fun v : chartSections V C => evalLinear V C f v)
        (nativeActualMeetSectionsIncl_natural W U V h T x)
    _ = z (evalLinear U C f (eU x)) := evalLinear_restrict U V h C f (eU x)
    _ = z (eU (fU x)) :=
      congrArg (fun y : chartSections U C => z y) (nativeActualMeetInsideEndRead_eval W U hU T f x).symm
    _ = _ := (nativeActualMeetSectionsIncl_natural W U V h T (fU x)).symm

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

theorem nativeD5OriginalCechMeetEnd_reads_face (K : Type u) [Field K] [CharZero K]
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K a))
    {s t : Finset (Fin 6)} (hs : s.Nonempty) (h : s ⊆ t)
    (f : nativeD5OriginalCechCoefficientSheaf K T s ⟶ nativeD5OriginalCechCoefficientSheaf K T s) :
    let U := nativeD5OriginalSixOrderedAtlas K
    let W := nativeAtlasFiniteIntersection U s
    let V := nativeAtlasFiniteIntersection U t
    let l := nativeAtlasFiniteIntersection_subset U h
    let P := nativeD5OriginalSixLocalizedFaces K T point
    (P.face hs h).map (nativeActualMeetInsideEndRead W W le_rfl T f) =
      nativeActualMeetInsideEndRead W V l T f := by
  let U := nativeD5OriginalSixOrderedAtlas K
  let W := nativeAtlasFiniteIntersection U s
  let V := nativeAtlasFiniteIntersection U t
  let l := nativeAtlasFiniteIntersection_subset U h
  let P := nativeD5OriginalSixLocalizedFaces K T point
  let b := nativeActualMeetInsideEndRead W W le_rfl T f
  change (P.face hs h).map b = nativeActualMeetInsideEndRead W V l T f
  obtain ⟨_, _, unique⟩ := nativeActualSectionEnd_existsUnique_on_localizedOpen W V l T
    (P.denominators hs h) (P.ringLoc hs h) (P.modLoc hs h) b
  exact (unique _ ((P.face hs h).reads b)).trans
    ((unique _ (nativeActualMeetInsideEndRead_natural W W V le_rfl l T f)).symm)

#print axioms nativeActualMeetInsideEndRead_eval
#print axioms nativeActualMeetInsideEndRead_natural
#print axioms nativeD5OriginalCechMeetEnd_reads_face
end HigherReconstruction.D5ActualAffine
end
