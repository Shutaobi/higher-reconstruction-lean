import HigherReconstruction.DiagonalBRTVFoldTateHighComparison31
import HigherReconstruction.DiagonalBRTVSelectedHighKernelAug31

/-! Actual H⁰ detection for the high-tail augmentation in the selected
stalk. A zero cokernel class is an actual Fold boundary; the low Tate
primitive is used only to put its primitive in the actual high tail. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

theorem selectedHighKernelAug31_detect (hlow : PointLowTateExactNegative31 s hb)
    (x : (pointHighTailComplex31 s hb).cochain.X 0)
    (hx : selectedHighKernelAug31 s h hb x = 0) :
    ∃ y : (pointHighTailComplex31 s hb).cochain.X (-1),
      (pointHighTailComplex31 s hb).cochain.d (-1) y = x := by
  have hx' := congrArg (fun z : LinearMap.ker (s.comparison h hb) => z.val) hx
  change foldCokerRead31 s (point hb) (fun i => x.val (Sum.inl i)) = 0 at hx'
  obtain ⟨w,hw⟩ := (foldCokerRead31_ker s (point hb) _).mp hx'
  let v : PointParityRows31 hb → R := Sum.elim 0 w
  have hvf : pointFullFoldRow31 hb (-1) v := by
    intro i hi
    cases i with
    | inl j => rfl
    | inr j => exact (hi ⟨by decide,by decide⟩).elim
  have hvd : pointParityD31 s hb v = x.val := by
    funext i
    cases i with
    | inl j => exact congrFun hw j
    | inr j =>
      change foldReducedDZero31 s (point hb) 0 j = x.val (Sum.inr j)
      rw [map_zero, Pi.zero_apply, x.property (Sum.inr j) (fun hi => hi.2.1 rfl)]
  obtain ⟨y,hy⟩ := pointHighTailPrimitive_of_lowExact31 s hb hlow 0 le_rfl x ⟨v,hvf,hvd⟩
  refine ⟨y,Subtype.ext ?_⟩
  change (pointHighTailD31 s hb (-1) y).val = x.val
  rw [pointHighTailD31, dif_pos (show (-1:ℤ)+1≤0 by decide)]
  exact hy

#print axioms selectedHighKernelAug31_detect
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
