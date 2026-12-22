import HigherReconstruction.DiagonalSelectedTwExactPrinted

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct
open PointRecovery PointRecovery.Morita BRTV
open ResidueDual.Node.Chart (Equation)
open PrimeGrowth.Hypersurface

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5500

variable {k I J R S : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [CommRing S] [_root_.Algebra k R] [_root_.Algebra k S]
  [IsLocalRing R] [IsLocalRing S] {Z : Singularity k R} {W : Singularity k S}

theorem audit_cat_main_reverse (E : Equation k I R) (F : Equation k J S)
    (a : Singularity.FullSource (Fibre.ofEquiv E.coords) Z)
    (b : Singularity.FullSource (Fibre.ofEquiv F.coords) W)
    (geo : GeometricAt k) (kn : Hyperbolic.Periodicity k)
    (s : Representatives Z) (t : Representatives W)
    {m n : ℕ} (dm : Dimension R m) (dn : Dimension S n) :
    let c₁ := Nonempty (OnPerfect W.supported Z.supported)
    let c₃ := ∃ i j : ℕ, (0 < i ↔ m < n) ∧ (0 < j ↔ n < m) ∧
      Nonempty (Hyperbolic.rings E.F i ≃ₐ[k] Hyperbolic.rings F.F j)
    let c₄ := Nonempty (OnPerfect W.model Z.model)
    (c₃ → c₁) ∧ (c₃ → c₄) ∧ (c₄ → c₁) := by
  have up (w : E.AtDimensions F m n) : E.StableIsomorphism F :=
    E.lower_stable F ((E.at_dimensions F dm dn).mpr w)
  exact ⟨fun w => Derived.stable_supported_at E F geo a b (up w),
    fun w => stable_full E F geo kn a b (up w),
    fun p => full_supported a b E.nz E.sing F.nz F.sing s t p.some⟩

#print axioms audit_cat_main_reverse
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct
end
