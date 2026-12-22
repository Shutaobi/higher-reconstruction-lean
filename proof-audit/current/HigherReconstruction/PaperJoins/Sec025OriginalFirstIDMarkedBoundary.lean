import HigherReconstruction.LQProof
import HigherReconstruction.DiagonalEnrichedBoundaries

/- The arity-one mark in LQProof.first_id, in the same DG Hom complex.
No change of table, claim about higher Taylor rows, or new axiom. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open Characteristic.Unfold

variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ}
  {u : O → A} {m : Ops k A} {C : Category.{0,0,1} k} {objects : O → C.Obj}

/-- Lift the actual homology-unit equality to a literal equality on the
source corner's existing unitCell. The difference is one explicit linear
homotopy on ALL degree-zero inputs of the SAME marked Hom, not just at
the unit or in a quasi-equivalent replacement category. -/
theorem original_first_id_correct_by_boundary21
    (w : Objectwise H g u m) (i : O)
    (r : _root_.HigherReconstruction.DiagonalTower.Chain
      (zeroCode k (labels H g i i)) (C.dg.hom (objects i) (objects i)))
    (gap : C.dg.id (objects i) -
        r.app 0 (unitCell _ (w.corner_unit i) (w.corner_unit_degree i)) ∈
      _root_.HigherReconstruction.DiagonalEnriched.boundaries
        (C.dg.hom (objects i) (objects i)) 0) :
    ∃ (s : (zeroCode k (labels H g i i)).X 0 →ₗ[k]
          (C.dg.hom (objects i) (objects i)).X 0)
      (K : (zeroCode k (labels H g i i)).X 0 →ₗ[k]
          (C.dg.hom (objects i) (objects i)).X (-1)),
      s (unitCell _ (w.corner_unit i) (w.corner_unit_degree i)) = C.dg.id (objects i) ∧
      ∀ v, s v - r.app 0 v =
        atD (C.dg.hom (objects i) (objects i)) (-1) 0 (by omega) (K v) := by
  classical
  let V := (zeroCode k (labels H g i i)).X 0
  let B := C.dg.hom (objects i) (objects i)
  let e : V := unitCell _ (w.corner_unit i) (w.corner_unit_degree i)
  let f : V →ₗ[k] B.X 0 := r.app 0
  let l : V →ₗ[k] k := {
    toFun := fun v => v.val (w.corner_unit i)
    map_add' := by
      intro v t
      change (v.val + t.val) (w.corner_unit i) =
        v.val (w.corner_unit i) + t.val (w.corner_unit i)
      simp only [Finsupp.add_apply]
    map_smul' := by
      intro c v
      change (c • v.val) (w.corner_unit i) = c • v.val (w.corner_unit i)
      simp only [Finsupp.smul_apply] }
  have le : l e = 1 := by
    change (Finsupp.single (w.corner_unit i) (1 : k)) (w.corner_unit i) = 1
    simp
  let Δ : B.X 0 := C.dg.id (objects i) - f e
  have hb : Δ ∈ _root_.HigherReconstruction.DiagonalEnriched.boundaries B 0 := gap
  have hr : Δ ∈ LinearMap.range (atD B (-1) 0 (by omega)) := by
    simpa only [_root_.HigherReconstruction.DiagonalEnriched.boundaries, zero_sub] using hb
  obtain ⟨z,hz⟩ := hr
  let s : V →ₗ[k] B.X 0 := f + l.smulRight Δ
  let K : V →ₗ[k] B.X (-1) := l.smulRight z
  refine ⟨s,K,?_,?_⟩
  · change f e + l e • Δ = C.dg.id (objects i)
    rw [le,one_smul]
    dsimp only [Δ]
    abel
  · intro v
    change f v + l v • Δ - f v = (atD B (-1) 0 (by omega)) (l v • z)
    rw [map_smul,hz]
    abel

#print axioms original_first_id_correct_by_boundary21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end