import HigherReconstruction.LWSplit
/-! Normalize the primitive once at every actual Hom block. The formula
uses only the field splitting of the outgoing differential. The
correction h_n=t_n(1-t_{n+1}d_{n+1}-ι_{n+1}π_{n+1}) makes both side
conditions and h²=0 literal identities. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5700
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

open DiagonalTensor
variable (i j : Slot.{0})
local notation "U" => Ch S i j
local notation "P" => project S i j
local notation "I" => lift S i j

def rightLift (n : ℤ) : (U).X (n+1) →ₗ[k] (U).X n :=
  liftD (U) n - ((I) n).comp (((P) n).comp (liftD (U) n))

theorem rightLift_at (n : ℤ) (x : (U).X (n+1)) :
    rightLift S i j n x = liftD (U) n x - (I) n ((P) n (liftD (U) n x)) := rfl

theorem rightLift_d (n : ℤ) (x : (U).X n) :
    (U).d n (rightLift S i j n ((U).d n x)) = (U).d n x := by
  rw [rightLift_at,map_sub,lift_cycle,sub_zero,d_liftD]

theorem project_right (n : ℤ) (x : (U).X (n+1)) :
    (P) n (rightLift S i j n x) = 0 := by
  rw [rightLift_at,map_sub,project_lift,sub_self]

def remainder (n : ℤ) : (U).X n →ₗ[k] (U).X n :=
  LinearMap.id - (rightLift S i j n).comp ((U).d n) - ((I) n).comp ((P) n)

theorem remainder_at (n : ℤ) (x : (U).X n) :
    remainder S i j n x = x - rightLift S i j n ((U).d n x) - (I) n ((P) n x) := rfl

theorem remainder_exact (n : ℤ) (x : (U).X n) :
    remainder S i j n x ∈ boundaries (U) n := by
  have h : (U).d n (remainder S i j n x) = 0 := by
    rw [remainder_at,map_sub,map_sub,lift_cycle,rightLift_d,sub_self,sub_zero]
  let z : cycles (U) n := ⟨_,h⟩
  have hz : DiagonalClasses.cls (U) n z = 0 := by
    rw [← project_cycle]
    change (P) n (remainder S i j n x) = 0
    rw [remainder_at,map_sub,map_sub,project_right,project_lift,sub_zero,sub_self]
  exact (Submodule.Quotient.mk_eq_zero (exacts (U) n)).mp hz

def htpy (n : ℤ) : (U).X (n+1) →ₗ[k] (U).X n :=
  (rightLift S i j n).comp (remainder S i j (n+1))

theorem htpy_at (n : ℤ) (x : (U).X (n+1)) :
    htpy S i j n x = rightLift S i j n (remainder S i j (n+1) x) := rfl

theorem project_htpy (n : ℤ) (x : (U).X (n+1)) :
    (P) n (htpy S i j n x) = 0 := project_right S i j _ _

theorem htpy_lift (n : ℤ) (x : S.space i j (n+1)) :
    htpy S i j n ((I) (n+1) x) = 0 := by
  rw [htpy_at,remainder_at,lift_cycle,project_lift,map_zero,sub_zero,sub_self,map_zero]

theorem differential_htpy (n : ℤ) (x : (U).X (n+1)) :
    (U).d n (htpy S i j n x) = remainder S i j (n+1) x := by
  obtain ⟨y,hy⟩ := (boundary_at (D:=U) (n:=n) _).mp (remainder_exact S i j (n+1) x)
  rw [htpy_at,← hy,rightLift_d]

theorem htpy_differential (n : ℤ) (x : (U).X n) :
    htpy S i j n ((U).d n x) = rightLift S i j n ((U).d n x) := by
  rw [htpy_at,remainder_at,(U).dd,project_d,map_zero,map_zero,sub_zero,sub_zero]

theorem deformation (n : ℤ) (x : (U).X (n+1)) :
    (U).d n (htpy S i j n x) + htpy S i j (n+1) ((U).d (n+1) x) =
      x - (I) (n+1) ((P) (n+1) x) := by
  rw [differential_htpy,htpy_differential,remainder_at]
  abel

theorem normalized (n : ℤ) (x : (U).X (n+1+1)) :
    htpy S i j n (htpy S i j (n+1) x) = 0 := by
  rw [htpy_at S i j n,remainder_at,differential_htpy,project_htpy,map_zero,sub_zero,
    htpy_at,sub_self,map_zero]

#print axioms project_htpy
#print axioms htpy_lift
#print axioms deformation
#print axioms normalized
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
