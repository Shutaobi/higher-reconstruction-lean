import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalRelationSpan21

/-! Two-sided multiples of the same relative relation differences.
Projected raw D kills their whole finite span once the parity
and D generator checks hold. No ideal/kernel identification or
quotient factorization is asserted. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeNormalRelationSandwiches21 : Set (RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :=
  {z | ∃ a x y b, RelativeNormalBlockRel21 S K x y ∧ z = a * (x-y) * b}

def relativeNormalRelationSandwichSpan21 :
    Submodule K (RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :=
  Submodule.span K (relativeNormalRelationSandwiches21 S K)

theorem relativeProjectedRawD_sandwich_zero21 (m : Ops K S.labels.Label)
    (a r b : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S))
    (hμ : relativeNormalBlockMk21 S K r = 0)
    (hσ : relativeNormalBlockMk21 S K (rawCobParity21 K (relativeRawDegreeIndex21 S) r) = 0)
    (hd : relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) r) = 0) :
    relativeProjectedRawDLinear21 S K m (a*r*b) = 0 := by
  change relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) (a*r*b)) = 0
  simp only [rawCobDifferential_leibniz21, map_add, map_mul, hμ, hσ, hd, mul_zero, zero_mul,
    add_zero]

theorem relativeProjectedRawD_sandwichSpan21 (m : Ops K S.labels.Label)
    (hσ : ∀ x y, RelativeNormalBlockRel21 S K x y →
      relativeNormalBlockMk21 S K (rawCobParity21 K (relativeRawDegreeIndex21 S) x) =
        relativeNormalBlockMk21 S K (rawCobParity21 K (relativeRawDegreeIndex21 S) y))
    (hd : ∀ x y, RelativeNormalBlockRel21 S K x y →
      relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) x) =
        relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) y)) :
    relativeNormalRelationSandwichSpan21 S K ≤ LinearMap.ker (relativeProjectedRawDLinear21 S K m) := by
  apply Submodule.span_le.mpr
  intro z hz
  change ∃ a x y b, RelativeNormalBlockRel21 S K x y ∧ z = a*(x-y)*b at hz
  obtain ⟨a,x,y,b,r,rfl⟩ := hz
  have he : relativeNormalBlockMk21 S K (x-y) = 0 := by
    rw [map_sub,relativeNormalBlockMk_rel21 S K r,sub_self]
  have hp : relativeNormalBlockMk21 S K (rawCobParity21 K (relativeRawDegreeIndex21 S) (x-y)) = 0 := by
    simp only [map_sub, hσ x y r, sub_self]
  have hD : relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) (x-y)) = 0 := by
    simp only [map_sub, hd x y r, sub_self]
  exact LinearMap.mem_ker.mpr (relativeProjectedRawD_sandwich_zero21 S K m a (x-y) b he hp hD)

#print axioms relativeProjectedRawD_sandwich_zero21
#print axioms relativeProjectedRawD_sandwichSpan21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
