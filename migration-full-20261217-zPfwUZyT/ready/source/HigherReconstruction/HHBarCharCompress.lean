import HigherReconstruction.HHBarCharCorner
import HigherReconstruction.HHBarCharOrder

/-!
Iterate the CAR corner over all omitted letters.  A single vacuum
projector works in every integer degree.  The cohomological signs
are inherited from the actual exterior operators.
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


def Vacant (S : Finset I) (x : ordinary k I) : Prop :=
  ∀ j ∈ S, Car.Corner (c (P k I) j) (rise k j) x

omit [Fintype I] in
theorem vacant_mono (h : S ⊆ T) (hx : Vacant T x) : Vacant S x :=
  fun _ hj => hx _ (h hj)

theorem core_vacant (h : S ⊆ T) (hx : x ∈ core k T S n) : Vacant S x := by
  intro j hj
  have e := (hx.2 j (h hj)).2
  rwa [Mode,if_pos hj] at e

/-- Vacuum projector and the graded equivalences it induces. -/
structure Compression (k : Type*) [Field k] (T S : Finset I) where
  P₀ : ordinary k I
  app : ∀ n, core k T ∅ n ≃ₗ[k] core k T S n
  entry : ∀ n x, (app n x).val = P₀ * x.val
  retract : ∀ x, Vacant S x → P₀ * x = x ∧ x * P₀ = x
  lift : ∀ z, (∀ j ∈ S, c (P k I) j z = 0) → P₀ z = z

namespace Compression

def start (k : Type*) [Field k] (T : Finset I) : Compression k T ∅ where
  P₀ := 1
  app _ := LinearEquiv.refl _ _
  entry _ x := (one_mul x.val).symm
  retract x _ := ⟨one_mul x,mul_one x⟩
  lift _ _ := rfl

def step (C : Compression k T S) (hi : i ∈ T) (hn : i ∉ S) :
    Compression k T (insert i S) where
  P₀ := projector k i * C.P₀
  app n := (C.app n).trans (project k hi hn n)
  entry n x := by
    change projector k i * (C.app n x).val = _
    rw [C.entry]
    exact (mul_assoc (projector k i) C.P₀ x.val).symm
  retract x h := by
    obtain ⟨l,r⟩ := (pair k i).corners (h i (Finset.mem_insert_self _ _))
    obtain ⟨l',r'⟩ := C.retract x (vacant_mono (Finset.subset_insert i S) h)
    exact ⟨by rw [mul_assoc,l',projector,l],by rw [← mul_assoc,projector,r,r']⟩
  lift z h := by
    change projector k i (C.P₀ z) = z
    rw [C.lift z (fun j hj => h j (Finset.mem_insert_of_mem hj))]
    have he := congrArg (fun u : ordinary k I => u z) (pair k i).law
    dsimp only at he
    rw [LinearMap.add_apply,Module.End.mul_apply (rise k i),h i
      (Finset.mem_insert_self _ _),map_zero,add_zero,Module.End.one_apply] at he
    exact he

theorem exists_of_subset (h : S ⊆ T) : Nonempty (Compression k T S) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨start k T⟩
  | @insert i S hi ih =>
    obtain ⟨D⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) h)
    exact ⟨D.step (h (Finset.mem_insert_self _ _)) hi⟩

def all (k : Type*) [Field k] (T : Finset I) : Compression k T T :=
  Classical.choice (exists_of_subset (Finset.Subset.refl T))

theorem unit_start (k : Type*) [Field k] (T : Finset I) : (1 : ordinary k I) ∈ core k T ∅ 0 := by
  rw [← body_core]
  refine ⟨good_one _,?_⟩
  intro j _
  rw [lower,delta_apply,map_one,mul_one,one_mul,sub_self]

variable (C : Compression k T T)

theorem proj_mem : C.P₀ ∈ core k T T 0 := by
  have h := (C.app 0 ⟨_,unit_start k T⟩).property
  rw [C.entry] at h
  simpa only [mul_one] using h

theorem projective : C.P₀ * C.P₀ = C.P₀ :=
  (C.retract _ (core_vacant (Finset.Subset.refl _) C.proj_mem)).1

theorem empty_iff (z : Λ (Target k I) I) :
    C.P₀ z = z ↔ ∀ j ∈ T, c (P k I) j z = 0 := by
  refine ⟨?_,C.lift _⟩
  intro h j hj
  have e := (core_vacant (Finset.Subset.refl T) C.proj_mem j hj).1
  rw [← h,← Module.End.mul_apply,e,LinearMap.zero_apply]

theorem product (hx : x ∈ core k T ∅ p) (hy : y ∈ core k T ∅ q) :
    (C.app (p+q) ⟨_,core_mul hx hy⟩).val =
      (C.app p ⟨x,hx⟩).val * (C.app q ⟨y,hy⟩).val := by
  have hr := (C.retract _ (core_vacant (Finset.Subset.refl _)
    (C.app p ⟨x,hx⟩).property)).2
  rw [C.entry,C.entry q,← mul_assoc _ C.P₀,hr,C.entry,mul_assoc]

/-- Fully expanded coefficients indexed by actual ordered exterior choices. -/
def exterior (l : List I) (h : l.Nodup) (e : l.toFinset = T) (n : ℤ) :
    space k T n ≃ₗ[k] ∀ m : Mask l, core k T T (out n l m) := by
  have a : space k T n = body k T ∅ n := by
    apply Submodule.ext
    intro x
    change x ∈ good k T n ↔ x ∈ good k T n ∧ ∀ j ∈ (∅ : Finset I), lower k j x = 0
    simp
  exact (LinearEquiv.ofEq _ _ a).trans
    ((expand k T l ∅ h (by simp) (by rw [Finset.empty_union,e]) n).trans
      (LinearEquiv.piCongrRight (fun m => (LinearEquiv.ofEq _ _ (body_core k T (out n l m))).trans
        (C.app (out n l m)))))

#print axioms all
#print axioms exterior
#print axioms product
#print axioms empty_iff
end Compression
end Axis
end HigherReconstruction.Characteristic.K
