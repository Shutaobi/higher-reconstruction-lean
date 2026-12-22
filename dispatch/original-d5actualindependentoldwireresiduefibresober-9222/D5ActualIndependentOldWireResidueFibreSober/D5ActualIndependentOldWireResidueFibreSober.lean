import D5ActualIndependentOldWireResidueFibre
import Mathlib.Topology.Sober

/-! Quasi-sobriety from the actual old residue-fibre Spec cover, with
its literal ring at each slot. No additional algebraic-geometry
library module or abstract replacement cover is required. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (x : PrimeSpectrum (HROriginalWireBase.Surface K))

theorem independentOldWireResidueFibre_quasiSober :
    QuasiSober (independentOldWireResidueFibre K x) := by
  let C := independentOldWireFieldFibreCover K (originalOldWireResidueRead x)
  apply C.isOpenCover_opensRange.quasiSober_iff_forall.mpr
  intro i
  let f := C.f i
  letI : IsOpenImmersion f := C.map_prop i
  letI : QuasiSober (C.X i) := by
    change QuasiSober (PrimeSpectrum (independentOldWireFieldChartRing K
      (originalOldWireResidueRead x) i))
    exact PrimeSpectrum.quasiSober
  exact f.isOpenEmbedding.isEmbedding.toHomeomorph.symm.isOpenEmbedding.quasiSober

#print axioms independentOldWireResidueFibre_quasiSober
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
