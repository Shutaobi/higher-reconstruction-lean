import HigherReconstruction.FormalDiagonalSubstitution
import Mathlib.RingTheory.Ideal.Maps

/-!
# Literal formal substitution z = y and its kernel

The coordinate change (z,y) ↦ (z+y,y) is inverted by substituting
(z−y,y). The difference between an arbitrary paired series and its
diagonal specialization factors through the actual zᵢ−yᵢ directions.
This uses the previously verified formal divided-difference identity,
not an abstract quotient relation.
-/

namespace HigherReconstruction.FormalDiagonalCoordinates

open MvPowerSeries FormalDividedDifference FormalDiagonalSubstitution

noncomputable section

variable {R I : Type*} [CommRing R] [Fintype I]

def liftY : MvPowerSeries I R →ₐ[R] PairSeries R I := substAlgHom y_ok

def close : I ⊕ I → MvPowerSeries I R := Sum.elim X X

theorem close_ok : HasSubst (close (R := R) (I := I)) :=
  hasSubst_of_constantCoeff_zero (by intro t; cases t <;> exact constantCoeff_X _)

def closeHom : PairSeries R I →ₐ[R] MvPowerSeries I R := substAlgHom close_ok

@[simp] theorem close_z (i : I) : closeHom (z (R := R) i) = X i :=
  substAlgHom_X close_ok (Sum.inl i)

@[simp] theorem close_y (i : I) : closeHom (y (R := R) i) = X i :=
  substAlgHom_X close_ok (Sum.inr i)

@[simp] theorem closeConst (c : R) :
    closeHom (I := I) (MvPowerSeries.C c) = MvPowerSeries.C c :=
  (closeHom (R := R)).commutes c

theorem close_liftY (F : MvPowerSeries I R) : closeHom (liftY F) = F := by
  rw [closeHom, liftY, substAlgHom_apply, substAlgHom_apply,
    subst_comp_subst_apply y_ok close_ok]
  have h : (fun s ↦ subst (close (R := R)) (y (R := R) s)) =
      (X : I → MvPowerSeries I R) := by
    funext i
    exact subst_X close_ok (Sum.inr i)
  rw [h, subst_self, id_eq]

def push : I ⊕ I → PairSeries R I := Sum.elim shift y

theorem push_ok : HasSubst (push (R := R) (I := I)) :=
  hasSubst_of_constantCoeff_zero (by intro t; cases t <;> simp [push, shift, z, y])

theorem back_push (G : PairSeries R I) :
    subst (back (R := R)) (subst (push (R := R)) G) = G := by
  rw [subst_comp_subst_apply push_ok back_ok]
  have h : (fun s ↦ subst (back (R := R)) (push (R := R) s)) =
      (X : I ⊕ I → PairSeries R I) := by
    funext s
    cases s <;> simp [push, shift, y, z, subst_add back_ok, subst_X back_ok, back]
  rw [h, subst_self, id_eq]

theorem cut_push (G : PairSeries R I) :
    cut (subst (push (R := R)) G) = liftY (closeHom G) := by
  rw [cut_is_subst, liftY, closeHom, substAlgHom_apply, substAlgHom_apply,
    subst_comp_subst_apply push_ok (HasSubst.smul_X _),
    subst_comp_subst_apply close_ok y_ok]
  congr 1
  funext s
  cases s <;> simp [push, shift, y, z, close, mask, subst_X (HasSubst.smul_X _),
    subst_add (HasSubst.smul_X _), subst_X y_ok]

variable {k : Type*} [Field k] [CharZero k] [Algebra k R]

/-- Constructed decomposition for **every** paired series, not just
an F originally depending on z alone. -/
theorem formal_difference (G : PairSeries R I) :
    G - liftY (closeHom G) =
      ∑ i : I, (z (R := R) i - y (R := R) i) *
        subst (back (R := R)) (average (k := k) i (subst (push (R := R)) G)) := by
  have h := congrArg (substAlgHom (R := R) (back_ok (R := R) (I := I)))
    (factor (k := k) (subst (push (R := R)) G))
  simp only [map_sub, map_sum, map_mul, substAlgHom_apply, back_push, cut_push,
    liftY, substAlgHom_apply, back_y, subst_X back_ok, back] at h
  simpa only [liftY, substAlgHom_apply] using h

include k in
theorem close_kernel (G : PairSeries R I) :
    closeHom G = 0 ↔ G ∈ Ideal.span (Set.range fun i : I ↦ z (R := R) i - y (R := R) i) := by
  constructor
  · intro h
    have eq := formal_difference (k := k) G
    rw [h, map_zero, sub_zero] at eq
    rw [eq]
    apply Ideal.sum_mem
    intro i _
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · intro h
    change G ∈ RingHom.ker (closeHom (R := R) (I := I)).toRingHom
    apply (Ideal.span_le.mpr ?_) h
    rintro _ ⟨i, rfl⟩
    change closeHom (z (R := R) i - y (R := R) i) = 0
    rw [map_sub, close_z, close_y, sub_self]

#print axioms close_liftY
#print axioms back_push
#print axioms cut_push
#print axioms formal_difference
#print axioms close_kernel

end

end HigherReconstruction.FormalDiagonalCoordinates

