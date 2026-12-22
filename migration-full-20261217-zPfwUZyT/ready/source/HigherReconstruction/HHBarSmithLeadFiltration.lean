import HigherReconstruction.HHBarSmithLeadBasis
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

/-! Exterior filtration in Smith Prop. 3.9: span of genuine words of
length < n. It is identified with a coordinate support condition in an
arbitrary unshifted monomial palette. -/
open KoszulModel.SmithPi (E₀)
namespace Palette
variable (T : Palette k I)

def below (k I : Type*) [Field k] [DecidableEq I] (n : ℕ) : Submodule k (E₀ k I) :=
  Submodule.span k {x | ∃ v : List I, v.length < n ∧ x = down k I (wedge k v)}

theorem word_size (v : List I) (j : T.S × ℤ) (hj : j ∈ (T.basic.repr (wedge k v)).support) :
    T.size j.1 = v.length := by
  by_contra h
  apply Finsupp.mem_support_iff.mp hj
  change T.evenFrame.basis.coord j (wedge k v) = 0
  rw [← T.evenFrame.coord j,LinearMap.comp_apply]
  have h' : wedge k v ∈ (evenLayers k I).slice v.length := in_exact _
  rw [(evenLayers k I).project_slice _ h',if_neg (show v.length ≠ T.evenFrame.e j from Ne.symm h),map_zero]

theorem decode_length (v : List I) (i : T.S) (h : v.length ≠ T.size i) :
    T.decode (down k I (wedge k v)) i = 0 := by
  change forget (T.basic.repr (up k I (down k I (wedge k v)))) i = 0
  rw [up_down_word,← Finsupp.sum_single (T.basic.repr (wedge k v)),
    map_finsuppSum,Finsupp.sum,Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  rw [forget_single,Finsupp.single_eq_of_ne]
  intro e
  exact h ((T.word_size v j hj).symm.trans (congrArg T.size e.symm))

theorem below_decode (n : ℕ) (z : E₀ k I) :
    z ∈ below k I n ↔ ∀ i, n ≤ T.size i → T.decode z i = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x h =>
      obtain ⟨v,q,rfl⟩ := h
      intro i k
      exact T.decode_length v i (by omega)
    | zero => intro i _; rw [map_zero,Finsupp.zero_apply]
    | add x y _ _ hx hy =>
      intro i r
      rw [map_add,Finsupp.add_apply,hx i r,hy i r,add_zero]
    | smul r x _ hx =>
      intro i e
      rw [map_smul,Finsupp.smul_apply,hx i e,smul_zero]
  · intro h
    have z' : T.encode (T.decode z) = z := T.evaluation.apply_symm_apply z
    rw [← z',← Finsupp.sum_single (T.decode z),map_finsuppSum,Finsupp.sum]
    apply Submodule.sum_mem
    intro i hi
    rw [T.encode_single]
    apply Submodule.smul_mem
    have q : T.size i < n := lt_of_not_ge (fun t => Finsupp.mem_support_iff.mp hi (h i t))
    exact Submodule.subset_span ⟨T.repr i,q,by rw [T.word_eq]⟩

end Palette
#print axioms Palette.word_size
#print axioms Palette.decode_length
#print axioms Palette.below_decode
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
