import HigherReconstruction.DiagonalBRTVFoldPointHighTailComplex31
import HigherReconstruction.DiagonalBRTVFoldCokerRRead31
import HigherReconstruction.DiagonalBRTVSYStalkOrdinaryConeKernelQuasi31
import HigherReconstruction.DiagonalExteriorPeak

/-! The actual finite high-tail complex has an explicit augmentation
to the stalk of ker(Fibre.comparison), not to another residue-object
model. This file checks the chain map, without assuming its quasi-
isomorphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open DiagonalMixed ExteriorFiniteBasis DiagonalWeights KoszulExteriorCone
open DiagonalTower PointRecovery PointRecovery.Morita DiagonalRight
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

theorem selectedFoldCokerHighAugsZero31 (y : Fold.Row (point hb) 0 → R)
    (hy : foldPointReducedHigh31 hb 0 1 y) :
    s.comparison h hb (foldCokerRead31 s (point hb) y) = 0 := by
  obtain ⟨a,rfl,ha⟩ := foldPointReducedHigh31_lift s hb 0 1 y hy
  rw [foldCokerRead31_read, Fibre.comparison_mk]
  have hv : (exteriorPiBasis (Target k I) I).repr a.val (DiagonalExterior.vacuum (Fintype.card I)) = 0 :=
    ha _ (by rw [show len I (DiagonalExterior.vacuum (Fintype.card I)) = 0 from vacuum_weight _]; decide)
  have hz : aug a.val = 0 := (aug_coord a.val).symm.trans hv
  rw [hz, Finsupp.zero_apply, map_zero, map_zero]

private def selectedHighEvenRead31 :
    (pointHighTailComplex31 s hb).cochain.X 0 →ₗ[R] (Fold.Row (point hb) 0 → R) where
  toFun x i := x.val (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsLocalRing R] in
private theorem selectedHighEvenRead31_high (x : (pointHighTailComplex31 s hb).cochain.X 0) :
    foldPointReducedHigh31 hb 0 1 (selectedHighEvenRead31 s hb x) := by
  intro i hi
  change x.val (Sum.inl i) = 0
  exact x.property _ (fun hm => (not_le_of_gt hi) hm.2.2)

def selectedHighKernelAug31 :
    (pointHighTailComplex31 s hb).cochain.X 0 →ₗ[R] LinearMap.ker (s.comparison h hb) :=
  ((foldCokerRead31 s (point hb)).comp (selectedHighEvenRead31 s hb)).codRestrict _
    (fun x => LinearMap.mem_ker.mpr
      (selectedFoldCokerHighAugsZero31 s h hb _ (selectedHighEvenRead31_high s hb x)))

theorem selectedHighKernelAug31_d (x : (pointHighTailComplex31 s hb).cochain.X (-1)) :
    selectedHighKernelAug31 s h hb ((pointHighTailComplex31 s hb).cochain.d (-1) x) = 0 := by
  apply Subtype.ext
  change foldCokerRead31 s (point hb)
    (fun i => (pointHighTailD31 s hb (-1) x).val (Sum.inl i)) = 0
  rw [pointHighTailD31, dif_pos (show (-1:ℤ)+1 ≤ 0 by decide)]
  change foldCokerRead31 s (point hb)
    (foldReducedDOne31 s (point hb) (fun j => x.val (Sum.inr j))) = 0
  exact foldCokerRead31_kills_d₁ s (point hb) _

variable (hFin : Module.Finite R (LinearMap.ker (s.comparison h hb)))
local notation "S₀" => object (ordinaryKernelCoh31 (s.comparison h hb) hFin)
local notation "T₀" => pointHighTailComplex31 s hb

private def selectedHighKernelChainApp31 (i : ℤ) : (T₀).cochain.X i →ₗ[R] (S₀).cochain.X i := by
  let g : (T₀).cochain.X 0 →ₗ[R] (S₀).cochain.X 0 := selectedHighKernelAug31 s h hb
  exact if e : i=0 then (castComponent S₀ e.symm).comp (g.comp (castComponent T₀ e)) else 0

private theorem selectedHighKernelChainApp31_zero (x : (T₀).cochain.X 0) :
    selectedHighKernelChainApp31 s h hb hFin 0 x = selectedHighKernelAug31 s h hb x := by
  rw [selectedHighKernelChainApp31, dif_pos (rfl : (0:ℤ)=0)]
  rfl

def selectedHighKernelChain31 : Chain (T₀).cochain (S₀).cochain where
  app := selectedHighKernelChainApp31 s h hb hFin
  comm i x := by
    change (0 : (S₀).cochain.X (i+1)) =
      selectedHighKernelChainApp31 s h hb hFin (i+1) ((T₀).cochain.d i x)
    by_cases hI : i+1=0
    · have h' : i=-1 := by omega
      subst i
      change (0 : LinearMap.ker (s.comparison h hb)) =
        selectedHighKernelChainApp31 s h hb hFin 0 ((T₀).cochain.d (-1) x)
      rw [selectedHighKernelChainApp31_zero, selectedHighKernelAug31_d]
    · rw [selectedHighKernelChainApp31, dif_neg hI, LinearMap.zero_apply]

#print axioms selectedFoldCokerHighAugsZero31
#print axioms selectedHighKernelAug31
#print axioms selectedHighKernelAug31_d
#print axioms selectedHighKernelChain31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
