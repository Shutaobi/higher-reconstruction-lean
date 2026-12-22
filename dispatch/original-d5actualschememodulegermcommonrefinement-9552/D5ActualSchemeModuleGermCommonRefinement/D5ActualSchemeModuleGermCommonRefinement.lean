import D5ActualAtlasSectionsRestriction
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! Equal actual scalar germs and equal actual module germs have
one common neighborhood on which both equalities hold. Here
the two stalks are the existing ring and additive stalks on X. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualSchemeModuleGerm_commonRefinement
    (M : X.Modules) (x : X) {U V : X.Opens} (hxU : x ∈ U) (hxV : x ∈ V)
    (r : chartRing U) (s : chartRing V) (z : chartSections U M) (w : chartSections V M)
    (hr : X.presheaf.germ U x hxU r = X.presheaf.germ V x hxV s)
    (hz : TopCat.Presheaf.germ M.val.presheaf U x hxU z = TopCat.Presheaf.germ M.val.presheaf V x hxV w) :
    ∃ (W : X.Opens) (_ : x ∈ W) (f : op U ⟶ op W) (g : op V ⟶ op W),
      (X.presheaf.map f).hom r = (X.presheaf.map g).hom s ∧
        M.val.presheaf.map f z = M.val.presheaf.map g w := by
  let F := M.val.presheaf
  let O := X.presheaf
  obtain ⟨P, hp, pU, pV, hpEq⟩ := TopCat.Presheaf.germ_eq O x hxU hxV r s hr
  obtain ⟨Q, hq, qU, qV, hqEq⟩ := TopCat.Presheaf.germ_eq F x hxU hxV z w hz
  let W := P ⊓ Q
  let l₀ : W ⟶ P := homOfLE inf_le_left
  let l₁ : W ⟶ Q := homOfLE inf_le_right
  let f : op U ⟶ op W := pU.op ≫ l₀.op
  let g : op V ⟶ op W := pV.op ≫ l₀.op
  refine ⟨W, ⟨hp, hq⟩, f, g, ?_, ?_⟩
  · change (O.map f).hom r = (O.map g).hom s
    calc
      _ = (O.map l₀.op).hom ((O.map pU.op).hom r) :=
        congrArg (fun k : O.obj (op U) ⟶ O.obj (op W) => k.hom r) (O.map_comp pU.op l₀.op)
      _ = (O.map l₀.op).hom ((O.map pV.op).hom s) :=
        congrArg (fun t : chartRing P => (O.map l₀.op).hom t) hpEq
      _ = _ := (congrArg (fun k : O.obj (op V) ⟶ O.obj (op W) => k.hom s)
        (O.map_comp pV.op l₀.op)).symm
  · change F.map f z = F.map g w
    have eU : f = qU.op ≫ l₁.op := Subsingleton.elim _ _
    have eV : g = qV.op ≫ l₁.op := Subsingleton.elim _ _
    calc
      _ = F.map (qU.op ≫ l₁.op) z := congrArg (fun k : op U ⟶ op W => F.map k z) eU
      _ = F.map l₁.op (F.map qU.op z) :=
        congrArg (fun k : F.obj (op U) ⟶ F.obj (op W) => k z) (F.map_comp qU.op l₁.op)
      _ = F.map l₁.op (F.map qV.op w) :=
        congrArg (fun t : chartSections Q M => F.map l₁.op t) hqEq
      _ = F.map (qV.op ≫ l₁.op) w :=
        (congrArg (fun k : F.obj (op V) ⟶ F.obj (op W) => k w) (F.map_comp qV.op l₁.op)).symm
      _ = _ := congrArg (fun k : op V ⟶ op W => F.map k w) eV.symm

#print axioms nativeActualSchemeModuleGerm_commonRefinement
end HigherReconstruction.D5ActualAffine
end
