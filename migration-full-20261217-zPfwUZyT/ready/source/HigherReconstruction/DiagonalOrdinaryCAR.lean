import HigherReconstruction.DiagonalOrdinaryK
import HigherReconstruction.DiagonalOrdinaryPeriods
import HigherReconstruction.DiagonalPairData
import HigherReconstruction.DiagonalCornerTests

/-!
# Both one-sided CAR presentations of B

The first computes cohomology by the vacuum row. The second uses the
top column because the second copy acts through the graded opposite.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalPoint
variable (b : I → P k I)

def unrestrict : Cochain.{max u v,max u v} (P k I) where
  X n := rows k I n
  d n := LinearMap.codRestrict (rows k I (n+1))
    (((delta (D b)).restrictScalars (P k I)).comp (rows k I n).subtype)
    (fun x => delta_wt b x.property)
  dd _ x := Subtype.ext (delta_sq _ _ x.val)

def ordered : Based.{max u v,max u v,0} (unrestrict b) where
  idx n := Slot (len I) n
  finite _ := by classical exact Fintype.ofFinite _
  basis n := pieceBasis (exteriorPiBasis (Target k I) I) (len I) n

namespace Side
def idx : Side → I → I ⊕ I
  | first => Sum.inl
  | second => Sum.inr

omit [Fintype I] in
theorem idx_inj (t : Side) : Function.Injective (idx (I := I) t) := by
  cases t
  · exact Sum.inl_injective
  · exact Sum.inr_injective

variable [DecidableEq I]

theorem kill_x (i : I) :
    delta (D b) (wedge (R := Target k I) (e (P k I) i)) =
      scalar (algebraMap (P k I) (Target k I) (X i)) := by
  rw [D,delta_wedge,e,rowAll_basis]
  rfl

theorem kill (t : Side) (i : I) (x : ordinary k I) :
    delta (D b) (create (idx t i) x) + create (idx t i) (delta (D b) x) = (X i : P k I) • x := by
  rw [← IsScalarTower.algebraMap_smul (Target k I) (X i : P k I)]
  cases t
  · exact left_homotopy _ (D b) _ _ (kill_x b i) x
  · exact right_homotopy _ _ _ _ (D_odd b) (D_odd b) (kill_x b i) x

variable (t : Side)

def H (i : I) (n : ℤ) : (unrestrict b).X (n+1) →ₗ[P k I] (unrestrict b).X n :=
  LinearMap.codRestrict (rows k I n)
    (((create (idx t i)).restrictScalars (P k I)).comp (rows k I (n+1)).subtype)
    (fun x => by
      have h := create_wt (idx t i) (n+1) x.val x.property
      rw [add_sub_cancel_right] at h
      exact h)

def L (i : I) (n : ℤ) : (unrestrict b).X n →ₗ[P k I] (unrestrict b).X (n+1) :=
  LinearMap.codRestrict (rows k I (n+1))
    (((erase (idx t i)).restrictScalars (P k I)).comp (rows k I n).subtype)
    (fun x => erase_wt (idx t i) n x.val x.property)

def car : DiagonalCreation.Data (unrestrict b) where
  H := H b t
  L := L b t
  nil i _ z := Subtype.ext (create_nil (idx t i) z.val)
  anti i j _ z := Subtype.ext (create_anti (idx t i) (idx t j) z.val)
  cross i j h _ z := Subtype.ext (eq_neg_iff_add_eq_zero.mpr
    ((erase_create (idx t i) (idx t j) z.val).trans (if_neg (fun h' => h (idx_inj t h')))))
  split i _ z := Subtype.ext ((erase_create (idx t i) (idx t i) z.val).trans (if_pos rfl))
  d i _ z := Subtype.ext (kill b t i z.val)

theorem car_apply (i : I) (n : ℤ) (x : (unrestrict b).X (n+1)) :
    ((car b t).H i n x).val = create (idx t i) x.val := rfl

#print axioms ordered
#print axioms car
end Side
end
end HigherReconstruction.DiagonalOrdinary
