import HROriginalKMAffineCechStructuralFaces

/-! Package the actual affine-open structure sheaf identifications
without changing either the scheme or its native pair/triple maps. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineCechTriangle
open HROriginalKMAffineSpecRead HROriginalKMAffineOpenStructureSections
universe u

def StructureFaceRead {X : Scheme.{u}} {R S : CommRingCat.{u}}
    (j : Spec R ⟶ X) (k : Spec S ⟶ X) [IsOpenImmersion j] [IsOpenImmersion k]
    (f : Spec S ⟶ Spec R) : Prop :=
  ∃ h : k.opensRange ≤ j.opensRange,
    X.presheaf.map (homOfLE h).op ≫ (nativeAffineImmersionSectionsIso k).hom =
      (nativeAffineImmersionSectionsIso j).hom ≫ nativeSpecMapRead f

private theorem structureFaceRead_of_over {X : Scheme.{u}} {R S : CommRingCat.{u}}
    (j : Spec R ⟶ X) (k : Spec S ⟶ X) [IsOpenImmersion j] [IsOpenImmersion k]
    (f : Spec S ⟶ Spec R) (hf : f ≫ j = k) :
    StructureFaceRead j k f := by
  have h : k.opensRange ≤ j.opensRange := by
    intro x hx
    change x ∈ Set.range k.base at hx
    obtain ⟨y,hy⟩ := hx
    exact ⟨f.base y,(congrArg (fun v : Spec S ⟶ X => v.base y) hf).trans hy⟩
  exact ⟨h,nativeAffineImmersionSectionsIso_natural j k h f hf⟩

variable {X : Scheme.{u}} (T : Diagram X)
variable [IsOpenImmersion T.iA] [IsOpenImmersion T.iB] [IsOpenImmersion T.iD]
local instance faceAB_open : IsOpenImmersion T.overAB := T.overAB_open
local instance faceAD_open : IsOpenImmersion T.overAD := T.overAD_open
local instance faceBD_open : IsOpenImmersion T.overBD := T.overBD_open
local instance faceTriple_open : IsOpenImmersion T.overTriple := T.overTriple_open

structure Diagram.StructuralCechRecognition : Prop where
  rangeAB : Set.range T.overAB.base = Set.range T.iA.base ∩ Set.range T.iB.base
  rangeAD : Set.range T.overAD.base = Set.range T.iA.base ∩ Set.range T.iD.base
  rangeBD : Set.range T.overBD.base = Set.range T.iB.base ∩ Set.range T.iD.base
  rangeTriple : Set.range T.overTriple.base = (Set.range T.iA.base ∩ Set.range T.iB.base) ∩ Set.range T.iD.base
  pairFst : StructureFaceRead T.iA T.overAB T.abA
  pairSnd : StructureFaceRead T.iB T.overAB T.abB
  tripleAB : StructureFaceRead T.overAB T.overTriple T.toAB
  tripleAD : StructureFaceRead T.overAD T.overTriple T.toAD
  tripleBD : StructureFaceRead T.overBD T.overTriple T.toBD

theorem Diagram.structuralCechRecognition : T.StructuralCechRecognition :=
  ⟨T.overAB_range,T.overAD_range,T.overBD_range,T.overTriple_range,
    structureFaceRead_of_over _ _ _ rfl,structureFaceRead_of_over _ _ _ T.overAB_snd,
    structureFaceRead_of_over _ _ _ T.triple_overAB,
    structureFaceRead_of_over _ _ _ T.triple_overAD,
    structureFaceRead_of_over _ _ _ T.triple_overBD⟩

#print axioms Diagram.structuralCechRecognition
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineCechTriangle
