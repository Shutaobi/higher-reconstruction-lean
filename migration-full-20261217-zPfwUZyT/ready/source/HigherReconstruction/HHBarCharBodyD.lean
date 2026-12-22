import HigherReconstruction.HHBarCharCompress
import HigherReconstruction.HHBarCharActiveD

/-!
The coefficient equivalence respects both composition and the
differential.  This is the active curved endomorphism complex
on the vacuum projector, tensored with the exterior letters.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

open Car


theorem base_mem [CharZero k] (ad : Adapted T b) : baseD T b ∈ core k T ∅ 1 := by
  refine ⟨base_grade T b,fun j hj => ⟨wipe_base ad hj,?_⟩⟩
  rw [Mode,if_neg (Finset.notMem_empty j)]
  exact ⟨cut_base ad hj,lower_base b hj⟩

theorem core_delta {z : ordinary k I} (hz : z ∈ core k T S 1)
    (hx : x ∈ core k T S n) : delta z x ∈ core k T S (n+1) := by
  have he := core_mul hz hx
  rw [add_comm 1 n] at he
  rw [delta_apply,parity_twist n _ hx.1]
  apply (core k T S _).sub_mem he
  apply core_mul _ hz
  unfold twist
  split
  · exact hx
  · exact (core k T S n).neg_mem hx

namespace Compression
variable (C : Compression k T T)

/-- d_f on the actual vacuum summand. -/
def active (b : I → P k I) := C.P₀ * baseD T b

theorem active_mem [CharZero k] (ad : Adapted T b) : C.active b ∈ core k T T 1 := by
  have h := (C.app 1 ⟨_,base_mem ad⟩).property
  rw [C.entry] at h
  exact h

theorem active_sq [CharZero k] (ad : Adapted T b) (hb : Splits F b) :
    C.active b * C.active b = AddMonoidAlgebra.single (1 : ℤ) F • C.P₀ := by
  have h := C.product (base_mem ad) (base_mem ad)
  rw [C.entry,C.entry] at h
  change C.P₀ * (baseD T b * baseD T b) = _ at h
  rw [base_sq ad,D_square b hb,CompletedDiagonalOperators.scalar,Algebra.algebraMap_eq_smul_one,
    mul_smul_comm,mul_one] at h
  exact h.symm

theorem delta_match [CharZero k] (ad : Adapted T b) (hx : x ∈ core k T ∅ n) :
    (C.app (n+1) ⟨_,core_delta (base_mem ad) hx⟩).val =
      delta (C.active b) (C.app n ⟨x,hx⟩).val := by
  have a := C.product (base_mem ad) hx
  have b' := C.product hx (base_mem ad)
  rw [C.entry,C.entry,C.entry] at a b'
  have hwt := (C.app n ⟨x,hx⟩).property.1
  rw [C.entry] at hwt
  rw [C.entry,C.entry]
  change C.P₀ * delta (baseD T b) x = delta (C.active b) (C.P₀*x)
  change C.P₀ * (baseD T b * x) = C.active b * (C.P₀*x) at a
  change C.P₀ * (x * baseD T b) = C.P₀*x * C.active b at b'
  rw [delta_apply,delta_apply,parity_twist n x hx.1,parity_twist n _ hwt,mul_sub,a]
  unfold twist
  split
  · rw [b']
  · rw [Point.negmul,Point.mulneg,Point.negmul,b']

end Compression

theorem peel_delta (ad : Adapted T b) (hi : i ∈ T) (x y : ordinary k I) :
    delta (D b) (x + c (P k I) i * y) =
    delta (D b) x - c (P k I) i * delta (D b) y := by
  have h : delta (D b) (c (P k I) i) = 0 :=
    omitted_closed (slot T) (fun j => ad.1 _ j.property) (⟨i,hi⟩ : T)
  rw [map_add,delta_mul,h,zero_mul,zero_add,(pair k i).cOdd,Point.negmul,sub_eq_add_neg]

theorem super_letter (hi : i ∈ T) (hx : x ∈ good k T n) :
    c (P k I) i * x = twist n x * c (P k I) i := by
  have h := (hx.2 i hi).1
  rwa [cut,delta_apply,parity_twist n _ hx.1,sub_eq_zero] at h

#print axioms Compression.delta_match
#print axioms Compression.active_sq
#print axioms peel_delta
#print axioms super_letter
end Axis
end HigherReconstruction.Characteristic.K
