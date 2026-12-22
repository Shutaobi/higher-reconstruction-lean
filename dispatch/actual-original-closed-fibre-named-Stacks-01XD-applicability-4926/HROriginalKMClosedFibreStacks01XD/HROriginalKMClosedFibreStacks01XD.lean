import HROriginalKMClosedFibreStructureCechH1
import HROriginalKMClosedFibreStructuralCechRecognition

/-!
# Named input and its application: Stacks 01FM and 01XD

The object is the original completed contraction's closed scheme
fibre, identified using its actual residue scalar. The six
original affine charts cover it; each nonempty finite intersection
is affine with the original inclusion. The signed cochain row of
the literal structure-sheaf sections is exact at degree one.

The coefficient sheaf for the classical comparison is O itself,
viewed as a module over O. Its local presentation is the free
rank-one presentation with generator 1 (Stacks 01BD); restriction
preserves this very generator. The alternating complex is the
one for the order with the five adjacent V charts first and the
sixth chart last (Stacks 01FM). Stacks 01XD compares this affine
cover Čech cohomology with sheaf cohomology. Neither derived
sheaf cohomology nor this comparison functor is introduced as
a new Lean axiom here. No comparison across the projection of
the fibre or against End(T) is asserted.
-/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local notation "Fκ" => publishedCompletedFieldFibre K c i hi (residue c)

structure PublishedClosedFibreStacks01XDInputs : Prop where
  cover : ∀ p : Fκ, ∃ a : Option (Fin 5),
    p ∈ Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base
  affineIntersections : ∀ (I : Finset (Option (Fin 5))), I.Nonempty →
    ∃ R : CommRingCat.{u}, Nonempty (Spec R ≅ (publishedClosedFibreFiniteOpen K c i hi I : Scheme.{u}))
  structureUnit : ∀ {U V : (Fκ).Opens} (h : V ≤ U),
    ((Fκ).presheaf.map (homOfLE h).op).hom (1 : Γ(Fκ, U)) = (1 : Γ(Fκ, V))
  cechExact : ∀ z : ClosedFibreStructureCechOne K c i hi, ClosedFibreStructureCechCocycle K c i hi z →
    ∃ p : ClosedFibreStructureCechZero K c i hi,
      (∀ a b (hab : a<b), closedStructureCech_d0 K c i hi (some a) (some b) (p (some a)) (p (some b)) = z.vv a b hab) ∧
      (∀ a, closedStructureCech_d0 K c i hi (some a) none (p (some a)) (p none) = z.sixth a)

theorem publishedClosedFibreStacks01XD_applicability :
    PublishedClosedFibreStacks01XDInputs K c i hi where
  cover := publishedClosedFibreAffineCechCover K c i hi
  affineIntersections := publishedClosedFibreAllNonemptyCechIntersectionsAffine K c i hi
  structureUnit := fun h => ((Fκ).presheaf.map (homOfLE h).op).hom.map_one
  cechExact := publishedClosedFibreStructureSectionsCechH1_zero K c i hi

#print axioms publishedClosedFibreStacks01XD_applicability
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
