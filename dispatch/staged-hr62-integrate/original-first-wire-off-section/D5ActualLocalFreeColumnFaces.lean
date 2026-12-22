import D5ActualLocalFreeColumnSplit

/-! The marked column inclusion and retraction commute with the actual
section and End localization arrows. Applied to the existing Cech faces,
this is the same T sector on those very intersections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

theorem nativeActualLocalFreeColumnRead_face
    (j : nativeStructureModule X ⟶ T) (U W : X.Opens) (h : W ≤ U)
    {S : Submonoid (chartRing U)} (r : NativeActualEndLocalization U W h T S)
    (f : NativeActualEndOnOpen T U) :
    nativeActualLocalFreeColumnRead j W (r.map f) =
      nativeActualSectionsRestriction U W h T (nativeActualLocalFreeColumnRead j U f) := by
  let jU : chartSections U T := j.val.app (op U) (1 : chartRing U)
  let jW : chartSections W T := j.val.app (op W) (1 : chartRing W)
  have hj : nativeActualSectionsRestriction U W h T jU = jW := by
    calc
      _ = j.val.app (op W)
          (nativeActualSectionsRestriction U W h (nativeStructureModule X) (1 : chartRing U)) :=
        (PresheafOfModules.naturality_apply j.val (homOfLE h).op (1 : chartRing U)).symm
      _ = jW := congrArg (fun z : chartRing W => j.val.app (op W) z)
        (nativeStructureModule_unit_restrict U W h)
  change r.map f jW = nativeActualSectionsRestriction U W h T (f jU)
  rw [← hj]
  exact r.reads f jU

theorem nativeActualLocalFreeColumn_face
    (p : T ⟶ nativeStructureModule X) (U W : X.Opens) (h : W ≤ U)
    {S : Submonoid (chartRing U)} (r : NativeActualEndLocalization U W h T S)
    (ringLoc : NativeActualRingLocalizes U W h S) (modLoc : NativeActualModuleLocalizes U W h T S)
    (x : chartSections U T) :
    r.map (nativeActualLocalFreeColumn p U x) =
      nativeActualLocalFreeColumn p W (nativeActualSectionsRestriction U W h T x) := by
  obtain ⟨_, _, unique⟩ := nativeActualSectionEnd_existsUnique_on_localizedOpen U W h T S
    ringLoc modLoc (nativeActualLocalFreeColumn p U x)
  refine (unique _ (r.reads _)).trans ((unique _ ?_).symm)
  intro y
  let ρ := nativeActualSectionsRestriction U W h T
  let pU : chartRing U := p.val.app (op U) y
  have hp : (p.val.app (op W) (ρ y) : chartRing W) =
      (X.presheaf.map (homOfLE h).op).hom pU :=
    PresheafOfModules.naturality_apply p.val (homOfLE h).op y
  change (p.val.app (op W) (ρ y) : chartRing W) • ρ x = ρ (pU • x)
  rw [hp]
  exact (T.val.map_smul (homOfLE h).op pU x).symm

#print axioms nativeActualLocalFreeColumnRead_face
#print axioms nativeActualLocalFreeColumn_face
end HigherReconstruction.D5ActualAffine
end
