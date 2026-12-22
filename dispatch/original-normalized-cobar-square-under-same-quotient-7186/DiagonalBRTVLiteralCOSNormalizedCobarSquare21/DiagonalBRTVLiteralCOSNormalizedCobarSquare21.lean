import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLeibniz21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarFreeSquare21

/-! Transport the verified raw square along the same normalized
quotient projection. Its surjectivity and the two commuting reads
suffice; this does not construct a grading or an eta quasi-isomorphism. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobDifferential_square_apply21 (st : StrictMinimal (susp J) u m)
    (y : NormalizedBlockAlgebra21 k u) :
    normalizedCobDifferential21 u st (normalizedCobDifferential21 u st y) = 0 := by
  have h : Function.Surjective (normalizedBlockMk21 (k:=k) u) :=
    RingQuot.mkAlgHom_surjective k (BlockUnitRel21 k u)
  obtain ⟨x,rfl⟩ := h y
  calc
    _ = normalizedCobDifferential21 u st
        (normalizedBlockMk21 (k:=k) u (rawCobDifferential21 m x)) :=
      congrArg (fun z : NormalizedBlockAlgebra21 k u => normalizedCobDifferential21 u st z)
        (normalizedCobDifferential_mk21 u st x)
    _ = normalizedBlockMk21 (k:=k) u (rawCobDifferential21 m (rawCobDifferential21 m x)) :=
      normalizedCobDifferential_mk21 u st (rawCobDifferential21 m x)
    _ = 0 := by rw [rawCobDifferential_square_apply21 m st.minimal,map_zero]

theorem normalizedCobDifferential_square21 (st : StrictMinimal (susp J) u m) :
    (normalizedCobDifferential21 u st).comp (normalizedCobDifferential21 u st) = 0 :=
  LinearMap.ext (normalizedCobDifferential_square_apply21 u st)

#print axioms normalizedCobDifferential_square_apply21
#print axioms normalizedCobDifferential_square21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
