import HigherReconstruction.DiagonalBRTVFoldCokerReductionRead31

/-! Descend the actual linear maps on the Fold parts to the coordinates
over the specified hypersurface R. Independence of the coefficient
lift is proved from the exact F kernel, before any product is composed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary
open PointRecovery PointRecovery.Morita DiagonalRight Axis.MatrixBar.FirstJet
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (U : Probe (P k I) (curvature F))
variable {i j : ℤ}

private theorem foldPartReduce31_addFun (n : ℤ) (x y : U.obj.part n) :
    foldPartReduce31 s U n (x+y) = foldPartReduce31 s U n x + foldPartReduce31 s U n y :=
  funext (fun a => foldPartReduce31_add s U n x y a)

private theorem foldPartReduce31_smulFun (n : ℤ) (a : P k I) (x : U.obj.part n) :
    foldPartReduce31 s U n (a • x) = s.π a • foldPartReduce31 s U n x := by
  funext w
  rw [Pi.smul_apply, smul_eq_mul]
  exact foldPartReduce31_smul s U n a x w

private def foldPartLift31 (n : ℤ) (x : Fold.Row U n → R) : U.obj.part n :=
  (foldPartReduce31_onto s U n x).choose

private theorem foldPartLift31_read (n : ℤ) (x : Fold.Row U n → R) :
    foldPartReduce31 s U n (foldPartLift31 s U n x) = x :=
  (foldPartReduce31_onto s U n x).choose_spec

private def foldPartReducedFun31 (L : U.obj.part i →ₗ[P k I] U.obj.part j)
    (x : Fold.Row U i → R) : Fold.Row U j → R := foldPartReduce31 s U j (L (foldPartLift31 s U i x))

private theorem foldPartReducedFun31_read (L : U.obj.part i →ₗ[P k I] U.obj.part j)
    (x : U.obj.part i) :
    foldPartReducedFun31 s U L (foldPartReduce31 s U i x) = foldPartReduce31 s U j (L x) := by
  change foldPartReduce31 s U j (L (foldPartLift31 s U i (foldPartReduce31 s U i x))) =
    foldPartReduce31 s U j (L x)
  apply (foldPartReduce31_eq_iff s U j _ _).mpr
  obtain ⟨w,hw⟩ := (foldPartReduce31_eq_iff s U i _ x).mp
    (foldPartLift31_read s U i (foldPartReduce31 s U i x))
  refine ⟨L w, ?_⟩
  rw [← map_smul, hw, map_sub]

def foldPartReducedMap31 (L : U.obj.part i →ₗ[P k I] U.obj.part j) :
    (Fold.Row U i → R) →ₗ[R] (Fold.Row U j → R) where
  toFun := foldPartReducedFun31 s U L
  map_add' x y := by
    obtain ⟨a,rfl⟩ := foldPartReduce31_onto s U i x
    obtain ⟨b,rfl⟩ := foldPartReduce31_onto s U i y
    rw [← foldPartReduce31_addFun s U i, foldPartReducedFun31_read s U,
      foldPartReducedFun31_read s U, foldPartReducedFun31_read s U, map_add, foldPartReduce31_addFun s U j]
  map_smul' r x := by
    obtain ⟨a,rfl⟩ := foldPartReduce31_onto s U i x
    obtain ⟨c,rfl⟩ := s.onto r
    change foldPartReducedFun31 s U L (s.π c • foldPartReduce31 s U i a) =
      s.π c • foldPartReducedFun31 s U L (foldPartReduce31 s U i a)
    rw [← foldPartReduce31_smulFun s U i, foldPartReducedFun31_read s U,
      foldPartReducedFun31_read s U, map_smul, foldPartReduce31_smulFun s U j]

theorem foldPartReducedMap31_read (L : U.obj.part i →ₗ[P k I] U.obj.part j)
    (x : U.obj.part i) :
    foldPartReducedMap31 s U L (foldPartReduce31 s U i x) = foldPartReduce31 s U j (L x) :=
  foldPartReducedFun31_read s U L x

theorem foldPartReducedMap31_comp {n : ℤ}
    (L : U.obj.part j →ₗ[P k I] U.obj.part n) (M : U.obj.part i →ₗ[P k I] U.obj.part j) :
    foldPartReducedMap31 s U (L.comp M) =
      (foldPartReducedMap31 s U L).comp (foldPartReducedMap31 s U M) := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := foldPartReduce31_onto s U i x
  change foldPartReducedMap31 s U (L.comp M) (foldPartReduce31 s U i a) =
    foldPartReducedMap31 s U L (foldPartReducedMap31 s U M (foldPartReduce31 s U i a))
  rw [foldPartReducedMap31_read s U, foldPartReducedMap31_read s U,
    foldPartReducedMap31_read s U, LinearMap.comp_apply]

#print axioms foldPartReducedMap31
#print axioms foldPartReducedMap31_read
#print axioms foldPartReducedMap31_comp
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
