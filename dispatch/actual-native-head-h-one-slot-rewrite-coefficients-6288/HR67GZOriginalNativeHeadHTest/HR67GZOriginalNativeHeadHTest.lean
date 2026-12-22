import HigherReconstruction.HR67ActualBarHeadHBlock
import HigherReconstruction.HR67GZOriginalTimeVertexGate

/-! Test the exact first h slot at the cut (empty prefix, original
suffix). The two tensors below are the actual projected tests in the
completed left and right corners, not chosen coefficients on a new model. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical TensorProduct
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}
variable (E : CoefficientDifferential (k:=k) q) (e : I)

def originalNativeHeadHTest (p : q.Path) :
    (((E.differential.algebra e).pointed.corners.pieces).word 1).V :=
  let D := (E.differential.algebra e).pointed
  D.l.proj.f (test k I J q ⟨e, [], trivial⟩) ⊗ₜ[k] D.r.proj.f (test k I J q p)

private theorem originalNativeHeadHLeft_read :
    let D := (E.differential.algebra e).pointed
    D.eL.e (D.l.proj.f (test k I J q ⟨e, [], trivial⟩)) = 1 := by
  let D := (E.differential.algebra e).pointed
  change D.l.lift D.eL.e (test k I J q ⟨e, [], trivial⟩) = 1
  rw [D.lifted_eL]
  change chart.values (vertex (k:=k) (q:=q) e) ⟨e, [], trivial⟩ = 1
  rw [vertex, LinearEquiv.apply_symm_apply]
  simp

private theorem originalNativeHeadHRight_read (x : Dual k (Test k I J q)) (p : q.Path)
    (hp : p.start = e) :
    let D := (E.differential.algebra e).pointed
    D.r.cut x (D.r.proj.f (test k I J q p)) = chart.values x p := by
  let D := (E.differential.algebra e).pointed
  change D.r.project x (test k I J q p) = _
  rw [D.project_r]
  have hm : D.mul D.e x = convolution (vertex e) x := by
    change (E.differential.algebra e).pointed.mul (vertex e) x = _
    rw [AlgebraData.mul_eq]
    rfl
  rw [hm, ← chart_test, CoefficientDifferential.coeff_mul]
  have hv : chart.values (vertex (k:=k) (q:=q) e) = atom (k:=k) (q:=q) e [] := by
    rw [vertex, LinearEquiv.apply_symm_apply]
    funext w
    by_cases h : w.start = e ∧ w.arrows = []
    · simp [atom, h]
    · simp [atom, h]
  rw [hv, originalCoefficientVertex_left, if_pos hp]

theorem originalNativeHeadH_word_read (x : Dual k (Test k I J q)) (p : q.Path)
    (hp : p.start = e) :
    let D := (E.differential.algebra e).pointed
    D.actualHeadHWord x 1 (originalNativeHeadHTest E e p) = chart.values x p := by
  let D := (E.differential.algebra e).pointed
  change D.actualHeadHWord x 1 (originalNativeHeadHTest E e p) = _
  rw [D.actualHeadHWord_put, Pieces.Products.put_apply]
  change pairing D.eL.e (D.r.cut x)
      (D.l.proj.f (test k I J q ⟨e, [], trivial⟩) ⊗ₜ[k] D.r.proj.f (test k I J q p)) = _
  rw [pairing_apply, originalNativeHeadHLeft_read E e, originalNativeHeadHRight_read E e x p hp,
    one_mul]

theorem originalNativeHeadH_d_read (x : Dual k (Test k I J q)) (p : q.Path)
    (hp : p.start = e) :
    let D := (E.differential.algebra e).pointed
    D.bar.d (D.actualHeadHWord x) 1 (originalNativeHeadHTest E e p) =
      -E.d (chart.values x) p := by
  let D := (E.differential.algebra e).pointed
  change D.bar.d (D.actualHeadHWord x) 1 (originalNativeHeadHTest E e p) = _
  rw [D.actualHeadHWord_d_slot_one]
  change -(pairing D.eL.e (D.r.cut (E.discreteModel.pc.d x))
      (D.l.proj.f (test k I J q ⟨e, [], trivial⟩) ⊗ₜ[k] D.r.proj.f (test k I J q p))) = _
  rw [pairing_apply, originalNativeHeadHLeft_read E e,
    originalNativeHeadHRight_read E e (E.discreteModel.pc.d x) p hp, one_mul]
  exact congrArg Neg.neg (congrFun (E.d_coeff x) p)

#print axioms originalNativeHeadH_word_read
#print axioms originalNativeHeadH_d_read
end HigherReconstruction.PCDual.GZ.Literal
end
