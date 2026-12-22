import HigherReconstruction.DiagonalObservedL
import HigherReconstruction.DiagonalTensorActions

/-!
# Explicit values of completed point tests on absolute pure tensors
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
open DiagonalTower DiagonalRight DiagonalPhi
variable {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalTensor Side
open DiagonalPoint DiagonalResidue
variable {n : ℤ}

theorem sandwich {R : Type*} [CommRing R] (x y : E R I) (i j l m : Leg I) :
    coeffs (x*(units R I (l,m)*y)) i j = coeffs x i l * coeffs y m j := by
  rw [coeffs_mul,Finset.sum_eq_single l]
  · rw [coeffs_mul,Finset.sum_eq_single m]
    · rw [coeffs_unit,if_pos ⟨rfl,rfl⟩,one_mul]
    · intro a _ h
      rw [coeffs_unit,if_neg (fun p => h p.2),zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · intro a _ h
    rw [coeffs_mul,Finset.sum_eq_zero,mul_zero]
    intro b _
    rw [coeffs_unit,if_neg (fun p => h p.1),zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem sandwich_twist {R : Type*} [CommRing R] (x y z : E R I) (i j : Leg I) (q : ℤ) :
    coeffs (x*(twist q z*y)) i j = twist q (coeffs (x*(z*y)) i j) := by
  unfold twist
  split
  · rfl
  · unfold coeffs
    rw [Module.End.mul_apply,Module.End.mul_apply,LinearMap.neg_apply,map_neg,map_neg,
      Finsupp.neg_apply]
    rfl

abbrev cellSign (q : ℤ) (i j : Leg I) : ℤ :=
  if q%2=0 then 0 else -(len I i - len I j)

theorem sign_unit (q : ℤ) (i j : Leg I) :
    signOp q (units (S k I) I (i,j)) =
      twist (cellSign q i j) (units (S k I) I (i,j)) := by
  rw [sign_apply,cellSign]
  split
  · simp [twist]
  · apply parity_twist
    intro a c
    change Mono _ (coeffs (units (S k I) I (i,j)) a c)
    rw [coeffs_unit]
    split
    · next e =>
      rcases e with ⟨rfl,rfl⟩
      change Mono (-(len I a-len I c)+len I a-len I c) (1 : S k I)
      rw [show -(len I a-len I c)+len I a-len I c=0 by omega]
      exact Mono.one
    · exact Mono.zero _

set_option maxHeartbeats 620000 in
set_option synthInstance.maxHeartbeats 96000 in
theorem observe_cell (i : Place n) (x : (ordinaryK b).X i.p) (y : (ordinaryK b).X i.q)
    (l m : Leg I) : observe hb (cell hb i x y) l m = twist (cellSign i.q l m)
      (embedPeriod k first (sample first x.val l) * embedPeriod k second (sample second y.val m)) := by
  rw [observe,cell_apply,sign_unit,sandwich_twist,sandwich,twist_map,
    (originL k I).map_mul,push,push,change_coeffs,change_coeffs,origin_push,
    origin_push,sampled,sampled]
  rfl

#print axioms sandwich
#print axioms sign_unit
#print axioms observe_cell
end
end HigherReconstruction.DiagonalOrdinary
