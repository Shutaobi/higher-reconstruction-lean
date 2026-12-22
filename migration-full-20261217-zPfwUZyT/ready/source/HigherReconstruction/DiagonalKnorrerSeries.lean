import HigherReconstruction.DiagonalKnorrerStable
import HigherReconstruction.DiagonalKnorrerPrinted
import HigherReconstruction.DiagonalBRTVOrdinary
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v w a d
variable {k : Type u} [Field k] {I : Type u} {J : Type w} [Fintype I] [DecidableEq I]
    [Fintype J] {R : Type u} [CommRing R] [Algebra k R] {F : P k I}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
namespace BRTV


namespace Hyperbolic
open PointRecovery.Morita.Z2

omit [DecidableEq I] in
section
abbrev Plus (I : Type u) := I ⊕ Bool

def old (i : I) : P k (Plus I) := X (.inl i)

def pair (b : Bool) : P k (Plus I) := X (.inr b)

theorem old_ok : HasSubst (old (I:=I) (k:=k)) :=
  hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)

def incl : P k I →ₐ[k] P k (Plus I) := substAlgHom old_ok

theorem incl_X (i : I) : incl (X i) = old (k:=k) i :=
  substAlgHom_X old_ok i

def drop : Plus I → P k I := Sum.elim X (fun _ => 0)

theorem drop_ok : HasSubst (drop (I:=I) (k:=k)) :=
  hasSubst_of_constantCoeff_zero (by intro i;cases i <;> simp [drop])

def atZero : P k (Plus I) →ₐ[k] P k I := substAlgHom drop_ok

theorem atZero_incl (F : P k I) : atZero (incl F) = F := by
  rw [atZero,incl,substAlgHom_apply,substAlgHom_apply,subst_comp_subst_apply old_ok drop_ok]
  have q : (fun i => subst (drop (I:=I) (k:=k)) (old (k:=k) i)) =
      (X : I → P k I) := by
    funext i
    exact subst_X drop_ok (.inl i)
  rw [q,subst_self,id_eq]

theorem atZero_pair (b : Bool) : atZero (pair b) = (0 : P k I) :=
  substAlgHom_X drop_ok (.inr b)

def add (F : P k I) : P k (Plus I) := incl F + pair false * pair true

theorem atZero_add (F : P k I) : atZero (add F) = F := by
  rw [add,map_add,map_mul,atZero_incl,atZero_pair,zero_mul,add_zero]

theorem nz (h : F ≠ 0) : add F ≠ 0 := fun e =>
  h ((atZero_add F).symm.trans ((congrArg atZero e).trans (map_zero _)))

end

theorem square (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) :
    add F ∈ IsLocalRing.maximalIdeal (P k (Plus I))^2 := by
  have e : Ideal.map incl (IsLocalRing.maximalIdeal (P k I)) ≤
      IsLocalRing.maximalIdeal (P k (Plus I)) := by
    rw [← coordinate_max,Ideal.map_le_iff_le_comap]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact (Fibre.max_iff _).mpr (by rw [incl_X,old,constantCoeff_X])
  apply Ideal.add_mem
  · apply (Ideal.pow_right_mono e 2)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem incl h
  · rw [pow_two]
    apply Ideal.mul_mem_mul <;> exact (Fibre.max_iff _).mpr (constantCoeff_X _)

#print axioms atZero_add
#print axioms nz
#print axioms square

end Hyperbolic
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
