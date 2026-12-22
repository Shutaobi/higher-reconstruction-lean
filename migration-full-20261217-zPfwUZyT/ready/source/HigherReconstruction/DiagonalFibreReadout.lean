import HigherReconstruction.DiagonalFibreMatrix
noncomputable section
namespace HigherReconstruction.PointRecovery.Fibre
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect LaurentEvaluateOne
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ} {U V L K : Probe (R k I) p}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

open DiagonalResidue

theorem basis_entry (x : (Maps U V).X n) (i : Slot U.frame.w V.frame.w n) :
    read x i.val.1 i.val.2 = constantCoeff (((homBasis U.frame V.frame).basis n).repr x i) := by
  rw [hom_repr,value]
  conv_lhs => rw [(mono x _ _).pack,at_one]
  rfl

theorem origin_of_read [Fintype I] (x : (Maps U V).X n) (h : read x = 0) :
    x ∈ origin U V n := by
  refine (mem_cut ((homBasis U.frame V.frame).basis n) Finset.univ 0 x).mpr ?_
  intro ij
  change ((homBasis U.frame V.frame).basis n).repr x ij ∈ _
  rw [zero_box,← basis_entry x ij,h]
  rfl

theorem read_of_origin [Fintype I] (x : (Maps U V).X n) (h : x ∈ origin U V n) :
    read x = 0 := by
  ext i j
  by_cases ij : 2*((n+V.frame.w i-U.frame.w j)/2) = n+V.frame.w i-U.frame.w j
  · let a : Slot U.frame.w V.frame.w n := ⟨(i,j),ij⟩
    exact (basis_entry x a).trans ((zero_box _).mp
      (((mem_cut ((homBasis U.frame V.frame).basis n) Finset.univ 0 x).mp h) a))
  · exact odd_zero x i j ij

/-- A matrix at the closed fibre lifts at all compatible slots. No condition
is put on its complementary-parity entries. -/
theorem lift (n : ℤ) (M : Matrix V.frame.idx U.frame.idx k) :
    ∃ x : (Maps U V).X n, ∀ i j, 2*((n+V.frame.w i-U.frame.w j)/2) = n+V.frame.w i-U.frame.w j →
      read x i j = M i j := by
  let f : Slot U.frame.w V.frame.w n → R k I := fun a => C (M a.val.1 a.val.2)
  obtain ⟨x,hx⟩ := (homCoordinates U.frame V.frame n).surjective f
  refine ⟨x,?_⟩
  intro i j hij
  let a : Slot U.frame.w V.frame.w n := ⟨(i,j),hij⟩
  have h : ((homBasis U.frame V.frame).basis n).repr x a = f a :=
    (Module.Basis.ofEquivFun_repr_apply (homCoordinates U.frame V.frame n) x a).trans
      (congrFun hx a)
  exact (basis_entry x a).trans ((congrArg (constantCoeff (σ:=I) (R:=k)) h).trans
    (constantCoeff_C _))

#print axioms basis_entry
#print axioms origin_of_read
#print axioms read_of_origin
#print axioms lift
end HigherReconstruction.PointRecovery.Fibre
end
