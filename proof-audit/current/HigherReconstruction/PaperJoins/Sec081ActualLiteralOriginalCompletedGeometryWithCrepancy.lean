import HigherReconstruction.PaperJoins.Sec081ActualOriginalGeometryBeforeCrepancy
import HigherReconstruction.PaperJoins.Sec081ActualOriginalSingularAndTransverseGeometry
import HigherReconstruction.PaperJoins.Sec081ActualLiteralKMCrepancyNamedDualityReader

/-! The full geometric assertions of original Thm 8.1 at one parameter.
The completed contraction remains the literal original completed model:
its crepancy is the structure-object iso of its actual named completed
upper shriek, produced internally from standard relative adjunction,
same old native top-line residue and actual flat base change. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMGenericGeometry
universe u v w
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

variable {K : Type u} [Field K] [CharZero K]
variable {c i : K} {hi : i ^ 2 = -1}
variable {old : NativeOriginalKMRationalResidueRead81 K}
variable {top : NativeOriginalKMArcTopRead81 c i hi old}
variable (D : NativeOriginalKMCrepancyGDRead81.{u,v,w} c i hi old top)

/-- Same actual geometry, true reduced singular curve and transverse A1,
and actual crepancy iso in the fixed native D_QC model. No arbitrary
proposition called Crepant is introduced. -/
structure ActualOriginal81CompletedGeometry : Prop where
  base : ActualOriginal81GeometryBeforeCrepancy K c i hi
  singular : ActualOriginal81SingularAndTransverseGeometry K c
  crepant : Nonempty (D.fcSharp.upper.obj D.Yc.O ≅ D.Xc.O)

theorem actualOriginal81CompletedGeometry
    (g : Original81NamedElementaryGeometryInputs K)
    (s : Original81NamedActualSingularGeometryInputs K) :
    ActualOriginal81CompletedGeometry D :=
  ⟨actualOriginal81GeometryBeforeCrepancy K c i hi g,
    actualOriginal81SingularAndTransverseGeometry K c s,
    ⟨D.completedCrepantIso⟩⟩

#print axioms actualOriginal81CompletedGeometry
end HigherReconstruction.D5ActualAffine
end
