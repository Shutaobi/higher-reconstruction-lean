import HigherReconstruction.HHBarCharVacuumStep
import HigherReconstruction.HHBarCharCentral

/-! The value of a linear combination of free contraction words is
represented by the Laurent algebra of the omitted contractions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalEnriched DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable [CharZero k] {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

variable (hb : Splits F b) (y : cycles ((probeH hb).c ()) 0)
    {A B : SourceEnd k I}


omit [CharZero k] in
theorem red_dir (i : Option I) :
    red k I (dir (S k I) i) = dir (Target k I) i := by
  cases i with
  | none => exact map_zero _
  | some i => exact change_take specialize i

omit [CharZero k] in
theorem small_dir (i : Option I) (hi : freeAxis T i) :
    small k I (dir (Target k I) i) ∈ central k T := by
  cases i with
  | none => rw [dir,map_zero]; exact Subalgebra.zero_mem _
  | some i =>
    rw [small,dir,change_take]
    exact central_take i hi

def Seen (T : Finset I) (A : SourceEnd k I) : Prop :=
  ∃ X : ordinary k I, small k I X ∈ central k T ∧
    ∀ f, observe hb y A f = origin k I (pairing X f)

namespace Seen
variable {hb y}

omit [DecidableEq I] in
theorem one (hy : sendB hb 0 y = bUnit hb) : Seen hb y T 1 := by
  refine ⟨1,by rw [map_one]; exact Subalgebra.one_mem _,?_⟩
  intro f
  have h : pairing (sendB hb 0 y).val.val f = read k I (y.val.val f) :=
    augment_formula hb 0 y.val f
  rw [hy] at h
  exact congrArg (origin k I) h.symm

omit [DecidableEq I] in
theorem add (a : Seen hb y T A) (b : Seen hb y T B) : Seen hb y T (A+B) := by
  obtain ⟨X,hx,ex⟩ := a
  obtain ⟨Y,hy,ey⟩ := b
  refine ⟨X+Y,by rw [map_add]; exact Subalgebra.add_mem _ hx hy,?_⟩
  intro f
  have h : observe hb y (A+B) f = observe hb y A f + observe hb y B f := by
    rw [observe,LinearMap.add_apply,map_add,map_add]
    rfl
  rw [h,ex f,ey f,pair_apply,pair_apply,pair_apply,add_mul,map_add,map_add]

omit [DecidableEq I] in
theorem smul (r : S k I) (a : Seen hb y T A) : Seen hb y T (r • A) := by
  obtain ⟨X,hx,ex⟩ := a
  refine ⟨specialize r • X,?_,?_⟩
  · rw [small,change_smul]
    exact (central k T).smul_mem hx _
  · intro f
    have h : observe hb y (r • A) f = origin k I (specialize r) * observe hb y A f := by
      rw [observe,LinearMap.smul_apply,map_smul,smul_S,map_mul]
      rfl
    rw [h,ex f,pair_apply,pair_apply,smul_mul_assoc,map_smul,smul_eq_mul,map_mul (origin k I)]

omit [DecidableEq I] in
theorem neg (a : Seen hb y T A) : Seen hb y T (-A) := by
  obtain ⟨X,hx,ex⟩ := a
  refine ⟨-X,by rw [map_neg]; exact (central k T).neg_mem hx,?_⟩
  intro f
  have h : observe hb y (-A) f = -observe hb y A f := by
    rw [observe,LinearMap.neg_apply,map_neg,map_neg]
    rfl
  rw [h,ex f,pair_apply,pair_apply,
    show -X * red k I f = -(X * red k I f) from LinearMap.ext fun _ => rfl,map_neg,map_neg]

theorem prepend (hc : Clean T b) (h : Switch F T A B) (a : Seen hb y T B)
    (i : Option I) (hi : freeAxis T i) :
    Seen hb y T (Residual.take (S k I) i * A) := by
  obtain ⟨X,hx,ex⟩ := a
  refine ⟨X * dir (Target k I) i,?_,?_⟩
  · rw [map_mul]
    exact Subalgebra.mul_mem _ hx (small_dir i hi)
  · intro f
    rw [observe_step hb y hc h i hi,ex,pair_apply,pair_apply,map_mul (red k I),red_dir,mul_assoc]

end Seen

#print axioms Seen.one
#print axioms Seen.smul
#print axioms Seen.prepend
end HigherReconstruction.Characteristic.K
