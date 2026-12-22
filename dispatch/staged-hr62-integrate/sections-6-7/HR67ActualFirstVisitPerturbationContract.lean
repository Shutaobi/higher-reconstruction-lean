import HigherReconstruction.HR67ActualFirstVisitPerturbationUnit
import HigherReconstruction.HR67ActualFirstVisitKernelMask

/-! The actual corrected first-visit contraction on the kernel of the
original deletion map. This argument takes place on the same completed
h-product and uses the actual d², not a separate equation for internal²
on a new model or a comparison of arbitrary gradient rows. -/
noncomputable section
namespace HigherReconstruction.PCDual.Path.Model
open CompletedFiltration CompletedQuotient PCTensor
universe u
variable {k V I J : Type u} [Field k] [AddCommGroup V] [Module k V]
  {A : Discrete k V} {D : Pointed A} {q : GradedQuiver I J} {e : I}
  (M : Model q e D)

private theorem nativeFirstVisit_bar_split (T : Pointed A) (x : T.corners.pieces.Total) :
    T.bar.d x = T.corners.pieces.internal x + T.cuts.replaceH x :=
  T.cuts.total_d x

private theorem nativeFirstVisit_replace_sq (T : Pointed A) (x : T.corners.pieces.Total) :
    T.cuts.replaceH (T.cuts.replaceH x) = 0 := by
  funext j
  change T.cuts.faces.δ j (T.cuts.faces.δ (j+1) (x (j+1+1))) = 0
  exact T.cuts.faces.sq j (x (j+1+1))

private theorem nativeFirstVisit_d_internal (T : Pointed A) (x : T.corners.pieces.Total) :
    T.bar.d (T.corners.pieces.internal x) =
      -T.corners.pieces.internal (T.cuts.replaceH x) := by
  have h : T.corners.pieces.internal x = T.bar.d x - T.cuts.replaceH x := by
    rw [nativeFirstVisit_bar_split T x, add_sub_cancel_right]
  have hrep : T.bar.d (T.cuts.replaceH x) = T.corners.pieces.internal (T.cuts.replaceH x) := by
    rw [nativeFirstVisit_bar_split T (T.cuts.replaceH x), nativeFirstVisit_replace_sq T, add_zero]
  rw [h, map_sub, T.bar.sq, zero_sub, hrep]

theorem nativeFirstVisitInv_project (x : D.corners.pieces.Total) :
    M.project.f (M.nativeFirstVisitInv x) = M.project.f x := by
  simp only [M.project_apply, M.nativeFirstVisitInv_zero]

/-- dU = Ud₀ on the actual deletion kernel, for U=1+internal·S. -/
theorem nativeFirstVisitPerturb_intertwines (x : D.corners.pieces.Total)
    (hx : M.project.f x = 0) :
    D.bar.d (x + M.nativeFirstVisitStep x) =
      D.cuts.replaceH x + M.nativeFirstVisitStep (D.cuts.replaceH x) := by
  have hs :
      D.corners.pieces.internal (D.cuts.replaceH (M.nativeFirstVisitH x)) +
        D.corners.pieces.internal (M.nativeFirstVisitH (D.cuts.replaceH x)) =
      D.corners.pieces.internal x := by
    rw [← map_add, M.nativeFirstVisitH_contract_kernel x hx]
  calc
    D.bar.d (x + M.nativeFirstVisitStep x) =
        D.cuts.replaceH x + (D.corners.pieces.internal x -
          D.corners.pieces.internal (D.cuts.replaceH (M.nativeFirstVisitH x))) := by
      rw [map_add]
      change D.bar.d x + D.bar.d (D.corners.pieces.internal (M.nativeFirstVisitH x)) = _
      rw [nativeFirstVisit_bar_split D x, nativeFirstVisit_d_internal D]
      abel
    _ = D.cuts.replaceH x + M.nativeFirstVisitStep (D.cuts.replaceH x) := by
      change _ = D.cuts.replaceH x +
        D.corners.pieces.internal (M.nativeFirstVisitH (D.cuts.replaceH x))
      rw [← hs]
      abel

theorem nativeFirstVisitInv_comm (x : D.corners.pieces.Total) (hx : M.project.f x = 0) :
    M.nativeFirstVisitInv (D.bar.d x) = D.cuts.replaceH (M.nativeFirstVisitInv x) := by
  have hv : M.project.f (M.nativeFirstVisitInv x) = 0 := (M.nativeFirstVisitInv_project x).trans hx
  have hu := M.nativeFirstVisitPerturb_intertwines (M.nativeFirstVisitInv x) hv
  rw [M.nativeFirstVisitInv_right] at hu
  exact (congrArg M.nativeFirstVisitInv hu).trans
    (M.nativeFirstVisitInv_left (D.cuts.replaceH (M.nativeFirstVisitInv x)))

def nativeFirstVisitCorrected : Module.End k D.corners.pieces.Total :=
  M.nativeFirstVisitH.comp M.nativeFirstVisitInv

/-- A contraction identity on the literal completed product kernel,
before specifying a degreewise or topological interpretation. -/
theorem nativeFirstVisitCorrected_contract (x : D.corners.pieces.Total) (hx : M.project.f x = 0) :
    D.bar.d (M.nativeFirstVisitCorrected x) + M.nativeFirstVisitCorrected (D.bar.d x) = x := by
  let y := M.nativeFirstVisitInv x
  have hy : M.project.f y = 0 := (M.nativeFirstVisitInv_project x).trans hx
  have hc : M.nativeFirstVisitInv (D.bar.d x) = D.cuts.replaceH y :=
    M.nativeFirstVisitInv_comm x hx
  change D.bar.d (M.nativeFirstVisitH y) + M.nativeFirstVisitH (M.nativeFirstVisitInv (D.bar.d x)) = x
  rw [hc, nativeFirstVisit_bar_split D (M.nativeFirstVisitH y)]
  calc
    _ = (D.cuts.replaceH (M.nativeFirstVisitH y) +
        M.nativeFirstVisitH (D.cuts.replaceH y)) + M.nativeFirstVisitStep y := by
      change _ = (_ + _) + D.corners.pieces.internal (M.nativeFirstVisitH y)
      abel
    _ = y + M.nativeFirstVisitStep y := by rw [M.nativeFirstVisitH_contract_kernel y hy]
    _ = x := M.nativeFirstVisitInv_right x

theorem nativeFirstVisitCorrected_project (x : D.corners.pieces.Total) :
    M.project.f (M.nativeFirstVisitCorrected x) = 0 :=
  M.nativeFirstVisitH_project (M.nativeFirstVisitInv x)

#print axioms nativeFirstVisitPerturb_intertwines
#print axioms nativeFirstVisitInv_comm
#print axioms nativeFirstVisitCorrected_contract
#print axioms nativeFirstVisitCorrected_project
end HigherReconstruction.PCDual.Path.Model
end
