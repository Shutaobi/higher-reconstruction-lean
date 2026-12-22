import HigherReconstruction.HR67ActualCompletedHWordDegreePart
import HigherReconstruction.HR67ActualFirstVisitPerturbationContract
import HigherReconstruction.QDTarget

/-! Degreewise contraction of the actual deletion kernel, by projecting
the genuinely completed corrected H to the required homogeneous slice.
No choice of a replacement differential or new path basis is made. -/
noncomputable section
namespace HigherReconstruction.PCDual.Path.Model
open CompletedFiltration CompletedQuotient PCTensor
universe u
variable {k V I J : Type u} [Field k] [AddCommGroup V] [Module k V]
  {A : Discrete k V} {D : Pointed A} {q : GradedQuiver I J} {e : I}
  (M : Model q e D)

theorem nativeDegreePart_project_zero (n : ℤ) (x : D.corners.pieces.Total)
    (hx : M.project.f x = 0) : M.project.f (D.corners.pieces.nativeDegreePart n x) = 0 := by
  apply (M.kernel _).mpr
  intro p hp
  change x 0 (A.proj n (M.b p)) = 0
  rw [A.onPiece (M.degree p) n]
  split
  · exact (M.kernel x).mp hx p hp
  · exact map_zero (x 0)

theorem nativeFirstVisitCorrected_graded_contract {n : ℤ} (x : D.corners.pieces.Total)
    (hx : x ∈ D.bar.C n) (hk : M.project.f x = 0) :
    D.bar.d (D.corners.pieces.nativeDegreePart (n-1) (M.nativeFirstVisitCorrected x)) +
      D.corners.pieces.nativeDegreePart n (M.nativeFirstVisitCorrected (D.bar.d x)) = x := by
  have h := D.cuts.nativeDegreePart_d (n-1) (M.nativeFirstVisitCorrected x)
  rw [show n-1+1 = n by omega] at h
  have h' : D.bar.d (D.corners.pieces.nativeDegreePart (n-1) (M.nativeFirstVisitCorrected x)) =
      D.corners.pieces.nativeDegreePart n (D.bar.d (M.nativeFirstVisitCorrected x)) := h
  rw [h', ← map_add, M.nativeFirstVisitCorrected_contract x hk,
    D.corners.pieces.nativeDegreePart_of_mem n x hx]

/-- In the original graded deletion kernel every homogeneous cycle has
an explicit filling of degree one less, still in that same kernel. -/
theorem nativeFirstVisitCorrected_graded_fill {n : ℤ} (x : D.corners.pieces.Total)
    (hx : x ∈ D.bar.C n) (hk : M.project.f x = 0) (hd : D.bar.d x = 0) :
    ∃ y ∈ D.bar.C (n-1), M.project.f y = 0 ∧ D.bar.d y = x := by
  let y := D.corners.pieces.nativeDegreePart (n-1) (M.nativeFirstVisitCorrected x)
  refine ⟨y, D.corners.pieces.nativeDegreePart_mem (n-1) _,
    M.nativeDegreePart_project_zero (n-1) _ (M.nativeFirstVisitCorrected_project x), ?_⟩
  have hc := M.nativeFirstVisitCorrected_graded_contract x hx hk
  rw [hd, map_zero, map_zero, add_zero] at hc
  exact hc

#print axioms nativeDegreePart_project_zero
#print axioms nativeFirstVisitCorrected_graded_contract
#print axioms nativeFirstVisitCorrected_graded_fill
end HigherReconstruction.PCDual.Path.Model
end
