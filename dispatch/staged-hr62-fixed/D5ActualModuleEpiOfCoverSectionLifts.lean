import D5ActualModuleSectionsGluing

/-! An actual morphism of scheme modules is epi when every section
of its target has a preimage on a cover of each test open. The
proof uses ordinary separation of the actual target sheaf of a
pair of competing morphisms, not exactness of global sections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v

variable {X : Scheme.{u}} {M N : X.Modules} {I : Type v}

theorem nativeActualModule_epi_of_cover_section_lifts
    (f : M ⟶ N) (U : X.Opens → I → X.Opens)
    (inc : ∀ V i, U V i ≤ V) (cover : ∀ V, V ≤ ⨆ i, U V i)
    (hasPreimage : ∀ (V : X.Opens) (y : chartSections V N) (i : I),
      ∃ x : chartSections (U V i) M, f.val.app (op (U V i)) x =
        nativeActualSectionsRestriction V (U V i) (inc V i) N y) :
    Epi f := by
  constructor
  intro P g h eq
  apply SheafOfModules.hom_ext
  ext V y
  refine nativeActualModuleSections_eq_of_restrictions P (U V.unop) V.unop (inc V.unop)
    (cover V.unop) (g.val.app V y) (h.val.app V y) ?_
  intro i
  let W := U V.unop i
  let wv : W ≤ V.unop := inc V.unop i
  let z : chartSections W N := nativeActualSectionsRestriction V.unop W wv N y
  obtain ⟨x, hx⟩ := hasPreimage V.unop y i
  have cancelled : g.val.app (op W) (f.val.app (op W) x) =
      h.val.app (op W) (f.val.app (op W) x) :=
    congrArg (fun j : M ⟶ P => j.val.app (op W) x) eq
  calc
    _ = g.val.app (op W) z := (PresheafOfModules.naturality_apply g.val (homOfLE wv).op y).symm
    _ = g.val.app (op W) (f.val.app (op W) x) :=
      congrArg (fun q : chartSections W N => g.val.app (op W) q) hx.symm
    _ = h.val.app (op W) (f.val.app (op W) x) := cancelled
    _ = h.val.app (op W) z := congrArg (fun q : chartSections W N => h.val.app (op W) q) hx
    _ = _ := PresheafOfModules.naturality_apply h.val (homOfLE wv).op y

#print axioms nativeActualModule_epi_of_cover_section_lifts
end HigherReconstruction.D5ActualAffine
end
