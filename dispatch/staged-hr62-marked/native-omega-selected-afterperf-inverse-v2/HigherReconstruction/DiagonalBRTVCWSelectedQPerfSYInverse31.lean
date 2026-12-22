import HigherReconstruction.DiagonalBRTVCWOmegaFixedHomAfterPerf31
import HigherReconstruction.DiagonalBRTVCWSelectedCommonPerfInverse31
import HigherReconstruction.DiagonalBRTVCWSelectedNativeTwoSidedHZero31

/-! Evaluate the *same* common qPerf selected inverse on the identity
of the original source in the actual full SY H⁰ action. The result is
the already certified p ε i class; this is not read from an arbitrary
projection selected on the original S side. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedSYNativeInverse31
open CategoryTheory BoundedCoh StalkBounded
open DiagonalTower (Chain)
open DiagonalClasses (H cls onH)
open BoundedSingularHom (cochain thetaCycle CW73FirstDerivedHomInvariant31)
open BoundedSingularPre (nativeSYFixedHomH31 nativeSYFixedHomH_afterPerf31 nativeSYFixedHomH_afterPerf_map31)
open BoundedQuotient (selectedNativeCone31_perfect_actual selectedCommonPerfIso31 selectedCommonPerfIso31_hom)
open SelectedFirstLocalization (selectedArrow selectedAc)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable {I : Type u} [Fintype I] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "A₀" => object (s.cokernel (point hb))
local notation "B₀" => object (Coh.residue R)

theorem selectedQPerf_nativeSY_inverse_on_identity31
    (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    let G := nativeSYFixedHomH_afterPerf31 k A₀ (-1) hCW
    let e := selectedCommonPerfIso31 k s h hb (selectedNativeCone31_perfect_actual k s h hb hF)
    (G.map e.inv).unop
        (cls (cochain k A₀ A₀) 0 (thetaCycle k (A:=A₀) (B:=A₀) (Chain.id (A₀).cochain))) =
      selectedSYRightInverse31 k s h hb hCW hF := by
  let G := nativeSYFixedHomH_afterPerf31 k A₀ (-1) hCW
  let hK := selectedNativeCone31_perfect_actual k s h hb hF
  let e := selectedCommonPerfIso31 k s h hb hK
  let β := selectedSYRightInverse31 k s h hb hCW hF
  let idA := cls (cochain k A₀ A₀) 0 (thetaCycle k (A:=A₀) (B:=A₀) (Chain.id (A₀).cochain))
  have hmap : G.map e.hom = (nativeSYFixedHomH31 k A₀ ((-1 : ℤ)+1)).map (selectedArrow s h hb) := by
    rw [selectedCommonPerfIso31_hom]
    exact nativeSYFixedHomH_afterPerf_map31 k A₀ (-1) hCW (selectedArrow s h hb)
  have hβ : (G.map e.hom).unop β = idA := by
    rw [hmap]
    exact (selectedSYTwoSidedHZero_actual31 k s h hb hCW hF).1
  change (G.map e.inv).unop idA = β
  calc
    _ = (G.map e.inv).unop ((G.map e.hom).unop β) := congrArg (fun x => (G.map e.inv).unop x) hβ.symm
    _ = _ := by
      let bq := (qPerf31 R).obj ((qAc R).obj B₀)
      have hh : G.map e.inv ≫ G.map e.hom = 𝟙 (G.obj bq) := by
        rw [← G.map_comp, e.inv_hom_id, G.map_id]
      exact congrArg (fun z : G.obj bq ⟶ G.obj bq => z.unop β) hh

#print axioms selectedQPerf_nativeSY_inverse_on_identity31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedSYNativeInverse31
end
