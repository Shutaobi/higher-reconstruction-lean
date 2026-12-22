import HigherReconstruction.DiagonalBRTVFoldReducedPeriodicExact31
import HigherReconstruction.DiagonalBRTVCoh

/-! The native R-linear cokernel reader out of the reduced even Fold
row space. It agrees literally with the original coherent module
quotient, and has exactly the actual reduced odd differential as its image kernel. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary
open PointRecovery PointRecovery.Morita DiagonalRight Axis.MatrixBar.FirstJet
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (U : Probe (P k I) (curvature F))

private def foldCokerReadFun31 (x : Fold.Row U 0 → R) : (s.cokernel U).M :=
  (LinearMap.range (Fold.d₁ U)).mkQ ((foldPartReduce31_onto s U 0 x).choose)

private theorem foldCokerReadFun31_read (x : U.obj.part 0) :
    foldCokerReadFun31 s U (foldPartReduce31 s U 0 x) = (LinearMap.range (Fold.d₁ U)).mkQ x := by
  let v := (foldPartReduce31_onto s U 0 (foldPartReduce31 s U 0 x)).choose
  have h : foldPartReduce31 s U 0 v = foldPartReduce31 s U 0 x :=
    (foldPartReduce31_onto s U 0 (foldPartReduce31 s U 0 x)).choose_spec
  obtain ⟨a,ha⟩ := (foldPartReduce31_eq_iff s U 0 v x).mp h
  apply sub_eq_zero.mp
  change (LinearMap.range (Fold.d₁ U)).mkQ v - (LinearMap.range (Fold.d₁ U)).mkQ x = 0
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨Fold.d₀ U a, (Fold.square U a).trans ha⟩

def foldCokerRead31 : (Fold.Row U 0 → R) →ₗ[R] (s.cokernel U).M where
  toFun := foldCokerReadFun31 s U
  map_add' y z := by
    obtain ⟨x,rfl⟩ := foldPartReduce31_onto s U 0 y
    obtain ⟨v,rfl⟩ := foldPartReduce31_onto s U 0 z
    have ha : foldPartReduce31 s U 0 (x+v) = foldPartReduce31 s U 0 x + foldPartReduce31 s U 0 v :=
      funext (fun i => foldPartReduce31_add s U 0 x v i)
    rw [← ha, foldCokerReadFun31_read, foldCokerReadFun31_read, foldCokerReadFun31_read, map_add]
  map_smul' r y := by
    obtain ⟨x,rfl⟩ := foldPartReduce31_onto s U 0 y
    obtain ⟨a,rfl⟩ := s.onto r
    change foldCokerReadFun31 s U (s.π a • foldPartReduce31 s U 0 x) =
      s.π a • foldCokerReadFun31 s U (foldPartReduce31 s U 0 x)
    have ha : foldPartReduce31 s U 0 (a • x) = s.π a • foldPartReduce31 s U 0 x := by
      funext i
      exact foldPartReduce31_smul s U 0 a x i
    rw [← ha, foldCokerReadFun31_read, foldCokerReadFun31_read]
    exact (map_smul (LinearMap.range (Fold.d₁ U)).mkQ a x).trans
      (s.action_on_cokernel U ((LinearMap.range (Fold.d₁ U)).mkQ x) a).symm

theorem foldCokerRead31_read (x : U.obj.part 0) :
    foldCokerRead31 s U (foldPartReduce31 s U 0 x) = (LinearMap.range (Fold.d₁ U)).mkQ x :=
  foldCokerReadFun31_read s U x

theorem foldCokerRead31_onto : Function.Surjective (foldCokerRead31 s U) := by
  intro x
  obtain ⟨v,rfl⟩ := (LinearMap.range (Fold.d₁ U)).mkQ_surjective x
  exact ⟨foldPartReduce31 s U 0 v, foldCokerRead31_read s U v⟩

theorem foldCokerRead31_ker (x : Fold.Row U 0 → R) :
    foldCokerRead31 s U x = 0 ↔ ∃ y : Fold.Row U (-1) → R, foldReducedDOne31 s U y = x := by
  obtain ⟨v,rfl⟩ := foldPartReduce31_onto s U 0 x
  rw [foldCokerRead31_read s U v, foldCokerMk31_eq_zero_iff_reduce s U v]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨foldPartReduce31 s U (-1) y, ?_⟩
    unfold foldReducedDOne31
    rw [foldPartReducedMap31_read s U]
    exact hy.symm
  · rintro ⟨y,hy⟩
    obtain ⟨a,rfl⟩ := foldPartReduce31_onto s U (-1) y
    unfold foldReducedDOne31 at hy
    rw [foldPartReducedMap31_read s U] at hy
    exact ⟨a,hy.symm⟩

theorem foldCokerRead31_kills_d₁ (x : Fold.Row U (-1) → R) :
    foldCokerRead31 s U (foldReducedDOne31 s U x) = 0 :=
  (foldCokerRead31_ker s U _).mpr ⟨x,rfl⟩

#print axioms foldCokerRead31_read
#print axioms foldCokerRead31_onto
#print axioms foldCokerRead31_ker
#print axioms foldCokerRead31_kills_d₁
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
