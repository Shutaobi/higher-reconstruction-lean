import HigherReconstruction.DiagonalBRTVSelectedCommonCohWordRead31
import HigherReconstruction.DiagonalBRTVOriginalProjectionCycleSection31

/-!
Read the actual original common span in old S on the same selected
forward and inverse arrows. Their representatives are chosen in the
same original Hom complexes. This does not claim that the comparison
from all native perfect words is available.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory FormalDiagonalHessian MvPowerSeries PointRecovery PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
variable (hb : DiagonalMixed.Splits F b) (S : Singularity k R) (pv : Koszul s S)
variable (params : Parameters k I) (hF : F ≠ 0)
local notation "C₀" => s.cokernel (point hb)
local notation "N₀" => Coh.residue R
local notation "x₀" => S.coh.atModule C₀
local notation "y₀" => S.coh.atModule N₀
local notation "T" => S.model.dg

def selectedOriginalCommonMatch31 : (T).Match x₀ y₀ := by
  let i := selectedCohOriginalIso31 s h hb S pv params hF
  let f := originalProjectionCycle31 S (M:=C₀) (N:=N₀) (s.comparison h hb)
  let g := originalCycleSection31 S y₀ x₀ i.inv
  have hf : Table.degreeZero f = i.hom :=
    originalProjectionCycle_cls31 S (M:=C₀) (N:=N₀) (s.comparison h hb)
  have hg : Table.degreeZero g = i.inv := originalCycleSection_cls31 S y₀ x₀ i.inv
  refine ⟨f,g,?_,?_⟩
  · rw [hf,hg]
    exact i.hom_inv_id
  · rw [hf,hg]
    exact i.inv_hom_id

theorem selectedOriginalCommonMatch31_forward : Table.degreeZero
      (selectedOriginalCommonMatch31 s h hb S pv params hF).f =
    (selectedCohCommonToOriginal31 s h hb S pv params hF).map
      (oneExactIso31 (selectedCohAlpha31 s h hb)).hom :=
  (originalProjectionCycle_cls31 S (M:=C₀) (N:=N₀) (s.comparison h hb)).trans
    (selectedCommonCoh_originalHom31 s h hb S pv params hF).symm

theorem selectedOriginalCommonMatch31_inverse : Table.degreeZero
      (selectedOriginalCommonMatch31 s h hb S pv params hF).g =
    (selectedCohCommonToOriginal31 s h hb S pv params hF).map
      (oneExactIso31 (selectedCohAlpha31 s h hb)).inv :=
  (originalCycleSection_cls31 S y₀ x₀ (selectedCohOriginalIso31 s h hb S pv params hF).inv).trans
    (selectedCohCommonToOriginal_inv31 s h hb S pv params hF).symm

#print axioms selectedOriginalCommonMatch31
#print axioms selectedOriginalCommonMatch31_forward
#print axioms selectedOriginalCommonMatch31_inverse
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
