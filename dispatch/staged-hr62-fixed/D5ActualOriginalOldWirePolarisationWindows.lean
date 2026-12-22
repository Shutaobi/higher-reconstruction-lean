import D5ActualOriginalOldWireRelativeProjectiveFactors

/-! For each actual old projective factor use its two genuine
standard inverse-image windows and the original reciprocal overlap.
The two maps out of the common window read the two actual lines. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K]
local instance oldWirePolarisationRing : CommRing (HROriginalWireBase.Surface K) :=
  Ideal.Quotient.commRing (HROriginalWireBase.EquationIdeal K)
local notation "S" => HROriginalWireBase.Surface K

abbrev OriginalOldWirePolarisationChart (j : Option (Fin 4)) (b : Bool) : Scheme.{u} :=
  pullback (originalOldWireRelativeProjectiveFactor K j) (lineInclude S b)

abbrev originalOldWirePolarisationChartIncl (j : Option (Fin 4)) (b : Bool) :
    OriginalOldWirePolarisationChart K j b ⟶ independentOldRawScheme K :=
  pullback.fst _ _

abbrev originalOldWirePolarisationChartLine (j : Option (Fin 4)) (b : Bool) :
    OriginalOldWirePolarisationChart K j b ⟶ lineAffine S :=
  pullback.snd _ _

abbrev OriginalOldWirePolarisationOverlap (j : Option (Fin 4)) : Scheme.{u} :=
  pullback (originalOldWireRelativeProjectiveFactor K j) (lineLeft S ≫ lineInclude S false)

abbrev originalOldWirePolarisationOverlapIncl (j : Option (Fin 4)) :
    OriginalOldWirePolarisationOverlap K j ⟶ independentOldRawScheme K :=
  pullback.fst _ _

abbrev originalOldWirePolarisationOverlapLine (j : Option (Fin 4)) :
    OriginalOldWirePolarisationOverlap K j ⟶ lineCommon S :=
  pullback.snd _ _

def originalOldWirePolarisationOverlapLeg (b : Bool) : lineCommon S ⟶ lineAffine S :=
  match b with
  | false => lineLeft S
  | true => lineRight S

private theorem originalOldWirePolarisationOverlapLeg_condition (j : Option (Fin 4)) (b : Bool) :
    originalOldWirePolarisationOverlapIncl K j ≫ originalOldWireRelativeProjectiveFactor K j =
    (originalOldWirePolarisationOverlapLine K j ≫ originalOldWirePolarisationOverlapLeg K b) ≫
      lineInclude S b := by
  rw [Category.assoc]
  cases b
  · exact pullback.condition
  · rw [originalOldWirePolarisationOverlapLeg, ← lineOverlap_agrees S]
    exact pullback.condition

def originalOldWirePolarisationOverlapToChart (j : Option (Fin 4)) (b : Bool) :
    OriginalOldWirePolarisationOverlap K j ⟶ OriginalOldWirePolarisationChart K j b :=
  pullback.lift (originalOldWirePolarisationOverlapIncl K j)
    (originalOldWirePolarisationOverlapLine K j ≫ originalOldWirePolarisationOverlapLeg K b)
    (originalOldWirePolarisationOverlapLeg_condition K j b)

theorem originalOldWirePolarisationOverlapToChart_reads_old (j : Option (Fin 4)) (b : Bool) :
    originalOldWirePolarisationOverlapToChart K j b ≫ originalOldWirePolarisationChartIncl K j b =
      originalOldWirePolarisationOverlapIncl K j :=
  pullback.lift_fst _ _ _

theorem originalOldWirePolarisationOverlapToChart_reads_line (j : Option (Fin 4)) (b : Bool) :
    originalOldWirePolarisationOverlapToChart K j b ≫ originalOldWirePolarisationChartLine K j b =
      originalOldWirePolarisationOverlapLine K j ≫ originalOldWirePolarisationOverlapLeg K b :=
  pullback.lift_snd _ _ _

#print axioms originalOldWirePolarisationOverlapToChart
#print axioms originalOldWirePolarisationOverlapToChart_reads_old
#print axioms originalOldWirePolarisationOverlapToChart_reads_line
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
