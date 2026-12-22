import HigherReconstruction.DiagonalBRTVSelectedHighKernelAugOnto31
import HigherReconstruction.DiagonalBRTVSelectedHighKernelAugDetect31
import HigherReconstruction.DiagonalBRTVSYStalkKernelFiniteResolution31

/-! The actual high-tail augmentation is a quasi-isomorphism once
the actual low negative Tate condition is supplied. Both lift and
detection are shown on the original kernel stalk and the real finite
projective complex. No isomorphism in another quotient is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I]
variable [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
variable (hFin : Module.Finite R (LinearMap.ker (s.comparison h hb)))
local notation "T₀" => pointHighTailComplex31 s hb
local notation "U₀" => object (ordinaryKernelCoh31 (s.comparison h hb) hFin)

theorem selectedHighKernelChain31_read_zero (x : (T₀).cochain.X 0) :
    (selectedHighKernelChain31 s h hb hFin).app 0 x = selectedHighKernelAug31 s h hb x := by
  rfl

theorem selectedHighKernelChain31_quasi_of_low (hlow : PointLowTateExactNegative31 s hb)
    (hF : F ≠ 0) : Quasi (selectedHighKernelChain31 s h hb hFin) := by
  constructor
  · intro n y _
    by_cases hzero : n+1=0
    · have hn : n=(-1:ℤ) := by omega
      subst n
      obtain ⟨x,hx⟩ := selectedHighKernelAug31_onto s h hb y
      refine ⟨x,?_ ,0,?_⟩
      · letI : Subsingleton ((T₀).cochain.X ((-1:ℤ)+1+1)) :=
          pointHighTailTerm31_outside (R:=R) hb 1 (Or.inr (by decide))
        exact Subsingleton.elim _ _
      · rw [map_zero,add_zero]
        change (selectedHighKernelChain31 s h hb hFin).app 0 x = y
        exact (selectedHighKernelChain31_read_zero s h hb hFin x).trans hx
    · letI : Subsingleton ((U₀).cochain.X (n+1)) :=
        SYStalk.StalkComplex.nonzero_degree_trivial
          (ordinaryKernelCoh31 (s.comparison h hb) hFin) (n+1) hzero
      refine ⟨0,map_zero _,0,?_⟩
      exact Subsingleton.elim _ _
  · intro n x hx hD
    by_cases hzero : n+1=0
    · have hn : n=(-1:ℤ) := by omega
      subst n
      obtain ⟨w,hw⟩ := hD
      change (0 : LinearMap.ker (s.comparison h hb)) = (selectedHighKernelChain31 s h hb hFin).app 0 x at hw
      have ha : selectedHighKernelAug31 s h hb x = 0 :=
        (selectedHighKernelChain31_read_zero s h hb hFin x).symm.trans hw.symm
      exact selectedHighKernelAug31_detect s h hb hlow x ha
    · by_cases hn : n+1<0
      · have hc := congrArg Subtype.val hx
        change (pointHighTailD31 s hb (n+1) x).val = 0 at hc
        rw [pointHighTailD31,dif_pos (show n+1+1≤0 by omega)] at hc
        change pointParityD31 s hb x.val=0 at hc
        obtain ⟨y,hy⟩ := pointHighTailExactNegative_of_lowExact31 s hb hlow hF (n+1) hn x hc
        let v : PointParityRows31 hb → R := y.val
        have hv : v ∈ pointHighTailTerm31 (R:=R) hb n :=
          Eq.mp (congrArg (fun j : ℤ => v ∈ pointHighTailTerm31 (R:=R) hb j)
            (show n+1-1=n by omega)) y.property
        let a : (T₀).cochain.X n := ⟨v,hv⟩
        refine ⟨a,Subtype.ext ?_⟩
        change (pointHighTailD31 s hb n a).val=x.val
        rw [pointHighTailD31,dif_pos (show n+1≤0 by omega)]
        exact hy
      · letI : Subsingleton ((T₀).cochain.X (n+1)) :=
          pointHighTailTerm31_outside (R:=R) hb (n+1) (Or.inr (by omega))
        exact ⟨0,Subsingleton.elim _ _⟩

theorem selectedHighKernelFiniteResolution31_of_low (hlow : PointLowTateExactNegative31 s hb)
    (hF : F ≠ 0) :
    ordinaryKernelFiniteResolution31 (s.comparison h hb) hFin :=
  ⟨T₀,pointHighTailComplex31_projective s hb,selectedHighKernelChain31 s h hb hFin,
    selectedHighKernelChain31_quasi_of_low s h hb hFin hlow hF⟩

#print axioms selectedHighKernelChain31_read_zero
#print axioms selectedHighKernelChain31_quasi_of_low
#print axioms selectedHighKernelFiniteResolution31_of_low
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
