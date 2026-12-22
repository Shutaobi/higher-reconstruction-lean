import HigherReconstruction.DiagonalSection31CFOriginalA8CornerSectorInwardDense31
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.Separation.Hausdorff

/-! In a fixed genuine corner chart the phase and its first jet are
forced by the strictly inward read, whenever both candidate extensions
are C¹. The phase can be the actual smooth image of a named published
forgetful map, but this does not construct that map or its source. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Filter Topology

variable {b n : ℕ}

theorem cf31A8Corner_continuousExtensionUnique31 {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] (C : Finset (Slot b n))
    (O : Set (Chart ℝ b n)) (hO : IsOpen O) (p q : Chart ℝ b n → Y)
    (hp : ContinuousOn p O) (hq : ContinuousOn q O)
    (he : Set.EqOn p q (O ∩ cf31A8CornerStrict C)) :
    Set.EqOn p q (O ∩ cf31A8CornerSector C) :=
  he.of_subset_closure (hp.mono Set.inter_subset_left) (hq.mono Set.inter_subset_left)
    (fun _ hy => ⟨hy.1, cf31A8CornerStrict_subset_sector C hy.2⟩)
    (cf31A8CornerSector_openPart_subset_closureStrict31 C O hO)

theorem cf31A8Corner_fderivExtensionUnique31 {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (C : Finset (Slot b n))
    (O : Set (Chart ℝ b n)) (hO : IsOpen O) (p q : Chart ℝ b n → Y)
    (hp : ContDiffOn ℝ 1 p O) (hq : ContDiffOn ℝ 1 q O)
    (he : Set.EqOn p q (O ∩ cf31A8CornerStrict C)) :
    Set.EqOn (fderiv ℝ p) (fderiv ℝ q) (O ∩ cf31A8CornerSector C) := by
  apply cf31A8Corner_continuousExtensionUnique31 C O hO
    (fderiv ℝ p) (fderiv ℝ q)
    (hp.continuousOn_fderiv_of_isOpen hO le_rfl)
    (hq.continuousOn_fderiv_of_isOpen hO le_rfl)
  intro y hy
  have hN : ∀ᶠ z in 𝓝 y, z ∈ O ∩ cf31A8CornerStrict C :=
    (hO.inter (cf31A8CornerStrict_open C)).mem_nhds hy
  have hpeq : p =ᶠ[𝓝 y] q := Filter.Eventually.mono hN fun z hz => he hz
  exact hpeq.fderiv_eq

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8Corner_continuousExtensionUnique31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8Corner_fderivExtensionUnique31
