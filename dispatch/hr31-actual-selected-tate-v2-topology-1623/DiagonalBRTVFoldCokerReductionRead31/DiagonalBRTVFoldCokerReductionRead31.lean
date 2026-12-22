import HigherReconstruction.DiagonalBRTVFoldPartReduction31

/-! An exact representative-level reader for the original Fold cokernel
after reducing coefficients to the specified hypersurface. It uses the
actual other factor map d₀ to absorb F times a vector. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open DiagonalTower PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet DiagonalRight
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
variable (s : Fibre k R F) (U : Probe (P k I) (curvature F))

theorem foldPartReduce31_sub (n : ℤ) (x y : U.obj.part n) (i : Fold.Row U n) :
    foldPartReduce31 s U n (x-y) i = foldPartReduce31 s U n x i - foldPartReduce31 s U n y i := by
  simp only [foldPartReduce31, map_sub, Pi.sub_apply]

theorem foldPartReduce31_eq_iff (n : ℤ) (x y : U.obj.part n) :
    foldPartReduce31 s U n x = foldPartReduce31 s U n y ↔
      ∃ a : U.obj.part n, F • a = x-y := by
  rw [← foldPartReduce31_ker s U n (x-y)]
  constructor
  · intro h
    funext i
    exact (foldPartReduce31_sub s U n x y i).trans (sub_eq_zero.mpr (congrFun h i))
  · intro h
    funext i
    exact sub_eq_zero.mp ((foldPartReduce31_sub s U n x y i).symm.trans (congrFun h i))

/-- Only actual d₁ columns are used on the right. The lift is not
unique, but changing it by F times a vector does not change a cokernel
class, since d₁ d₀ = F on the same parity part. -/
theorem foldCokerMk31_eq_zero_iff_reduce (x : U.obj.part 0) :
    (LinearMap.range (Fold.d₁ U)).mkQ x = 0 ↔
      ∃ y : U.obj.part (-1), foldPartReduce31 s U 0 x = foldPartReduce31 s U 0 (Fold.d₁ U y) := by
  constructor
  · intro hx
    obtain ⟨y,rfl⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range (Fold.d₁ U))).mp hx
    exact ⟨y,rfl⟩
  · rintro ⟨y,hy⟩
    apply (Submodule.Quotient.mk_eq_zero (LinearMap.range (Fold.d₁ U))).mpr
    obtain ⟨a,ha⟩ := (foldPartReduce31_eq_iff s U 0 x (Fold.d₁ U y)).mp hy
    refine ⟨Fold.d₀ U a+y, ?_⟩
    rw [map_add, Fold.square, ha, sub_add_cancel]

#print axioms foldPartReduce31_sub
#print axioms foldPartReduce31_eq_iff
#print axioms foldCokerMk31_eq_zero_iff_reduce
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
