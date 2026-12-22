import HROriginalKMAffineOpenStructureSections
import HROriginalKMAffineCechTriangleOver

/-! On the actual affine Čech triangle the coordinate maps for
each of its genuine faces are the restrictions of the original
structure sheaf. The result applies before any sheaf-cohomology
comparison is invoked. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineCechTriangle
open HROriginalKMAffineSpecRead HROriginalKMAffineOpenStructureSections
universe u

private theorem range_le_of_over {A B X : Scheme.{u}} (j : A ⟶ X) (k : B ⟶ X)
    [IsOpenImmersion j] [IsOpenImmersion k] (f : B ⟶ A) (hf : f ≫ j = k) :
    k.opensRange ≤ j.opensRange := by
  intro x hx
  change x ∈ Set.range k.base at hx
  change x ∈ Set.range j.base
  obtain ⟨b,hb⟩ := hx
  have he := congrArg (fun t : B ⟶ X => t.base b) hf
  exact ⟨f.base b,he.trans hb⟩

variable {X : Scheme.{u}} (T : Diagram X)
variable [IsOpenImmersion T.iA] [IsOpenImmersion T.iB] [IsOpenImmersion T.iD]

local instance triangleAB_open : IsOpenImmersion T.overAB := T.overAB_open
local instance triangleAD_open : IsOpenImmersion T.overAD := T.overAD_open
local instance triangleBD_open : IsOpenImmersion T.overBD := T.overBD_open
local instance triangleWhole_open : IsOpenImmersion T.overTriple := T.overTriple_open

omit [IsOpenImmersion T.iD] in
theorem Diagram.structuralCechAB_fst :
    X.presheaf.map (homOfLE (range_le_of_over T.iA T.overAB T.abA rfl)).op ≫ (nativeAffineImmersionSectionsIso T.overAB).hom =
      (nativeAffineImmersionSectionsIso T.iA).hom ≫ nativeSpecMapRead T.abA :=
  nativeAffineImmersionSectionsIso_natural _ _ _ _ rfl

omit [IsOpenImmersion T.iD] in
theorem Diagram.structuralCechAB_snd :
    X.presheaf.map (homOfLE (range_le_of_over T.iB T.overAB T.abB T.overAB_snd)).op ≫ (nativeAffineImmersionSectionsIso T.overAB).hom =
      (nativeAffineImmersionSectionsIso T.iB).hom ≫ nativeSpecMapRead T.abB :=
  nativeAffineImmersionSectionsIso_natural _ _ _ _ T.overAB_snd

theorem Diagram.structuralCechTriple_ab :
    X.presheaf.map (homOfLE (range_le_of_over T.overAB T.overTriple T.toAB T.triple_overAB)).op ≫
        (nativeAffineImmersionSectionsIso T.overTriple).hom =
      (nativeAffineImmersionSectionsIso T.overAB).hom ≫ nativeSpecMapRead T.toAB :=
  nativeAffineImmersionSectionsIso_natural _ _ _ _ T.triple_overAB

theorem Diagram.structuralCechTriple_ad :
    X.presheaf.map (homOfLE (range_le_of_over T.overAD T.overTriple T.toAD T.triple_overAD)).op ≫
        (nativeAffineImmersionSectionsIso T.overTriple).hom =
      (nativeAffineImmersionSectionsIso T.overAD).hom ≫ nativeSpecMapRead T.toAD :=
  nativeAffineImmersionSectionsIso_natural _ _ _ _ T.triple_overAD

theorem Diagram.structuralCechTriple_bd :
    X.presheaf.map (homOfLE (range_le_of_over T.overBD T.overTriple T.toBD T.triple_overBD)).op ≫
        (nativeAffineImmersionSectionsIso T.overTriple).hom =
      (nativeAffineImmersionSectionsIso T.overBD).hom ≫ nativeSpecMapRead T.toBD :=
  nativeAffineImmersionSectionsIso_natural _ _ _ _ T.triple_overBD

#print axioms Diagram.structuralCechAB_fst
#print axioms Diagram.structuralCechAB_snd
#print axioms Diagram.structuralCechTriple_ab
#print axioms Diagram.structuralCechTriple_ad
#print axioms Diagram.structuralCechTriple_bd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineCechTriangle
