import HigherReconstruction.DiagonalSelectedTwFlowCycle

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Transport
open PointRecovery PointRecovery.Morita BRTV
open HHPrimitive
open ResidueDual.Node.Chart (Equation Morse)
open PrimeGrowth.Hypersurface

universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l] [Uncountable h]
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type z} [Field K] [LinearOrder K]
  {R S : Type} [CommRing R] [CommRing S]
  [_root_.Algebra k R] [_root_.Algebra k S] [IsLocalRing R] [IsLocalRing S]
  {Z : Singularity k R} {W : Singularity k S}

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7000

theorem audit_cat_main_five (E : Equation k I R) (F : Equation k J S) (M : Morse k)
    (src : Singularity.Comparison (E.split M) (E.chart M) Z)
    (tgt : Singularity.Comparison (F.split M) (F.chart M) W)
    (main : Singularity.FullSource (Fibre.ofEquiv E.coords) Z)
    (other : Singularity.FullSource (Fibre.ofEquiv F.coords) W)
    (roots : Block.RootCondition k) (d : Data E F M Z h l K)
    (geo : GeometricAt k) (kn : Hyperbolic.Periodicity k)
    (s : Representatives Z) (t : Representatives W)
    {m n : ℕ} (dm : Dimension R m) (dn : Dimension S n) :
    let c₁ := Nonempty (OnPerfect W.supported Z.supported)
    let c₂ := E.ResidualContact F M ∧
      (E.split M).quadraticCount % 2 = (F.split M).quadraticCount % 2
    let c₃ := ∃ i j : ℕ, (0 < i ↔ m < n) ∧ (0 < j ↔ n < m) ∧
      Nonempty (Hyperbolic.rings E.F i ≃ₐ[k] Hyperbolic.rings F.F j)
    let c₄ := Nonempty (OnPerfect W.model Z.model)
    (c₁ → c₂) ∧ (c₂ → c₃) ∧ (c₃ → c₁) ∧ (c₃ → c₄) ∧ (c₄ → c₁) := by
  obtain ⟨a,b,c,j,r⟩ := cycle E F M src tgt main other roots d geo kn s t
  have dim := E.at_dimensions F dm dn
  exact ⟨a, fun p => dim.mp (b p), fun p => c (dim.mpr p),
    fun p => j (dim.mpr p), r⟩

#print axioms audit_cat_main_five
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Transport
end
