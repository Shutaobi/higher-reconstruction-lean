import HigherReconstruction.OGModels
import HigherReconstruction.HR67GZOriginalTimeVertexGate

/-! The augmentation of the same original completed one-h product,
independent of its internal one-h differential coefficient. -/
noncomputable section
namespace HigherReconstruction.PCDual.Pointed
open CompletedFiltration PCTensor Pieces.Products
open scoped Classical
universe u
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V] {A : Discrete k V}
variable (D : Pointed A)

theorem actualBarHeadH_d_slot_zero (x : Dual k V) :
    D.bar.d (D.products.prod D.h (D.base.f x)) 0 = D.mul D.e x := by
  have hd := D.leibniz D.h_grade (D.base.f x)
  rw [D.dh, ← D.base.comm x] at hd
  have h0 : D.products.prod D.eWord (D.base.f x) 0 = D.mul D.e x := by
    change D.products.prod (D.base.f D.e) (D.base.f x) 0 = _
    rw [D.base_mul]
    exact put_apply 0 _
  have h1 : D.products.prod D.h (D.base.f (A.pc.d x)) 0 = 0 := by
    change D.products.prod (put (P:=D.corners.pieces) 1 D.hWord) (put 0 (A.pc.d x)) 0 = 0
    rw [D.products.prod_single]
    exact put_other 1 0 (by decide) _
  have h := congrArg (fun y : D.corners.pieces.Total => y 0) hd
  simpa only [Pi.add_apply, Pi.smul_apply, h0, h1, smul_zero, add_zero] using h

#print axioms actualBarHeadH_d_slot_zero
end HigherReconstruction.PCDual.Pointed

namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

/-- At the original based time generator, dh=e contributes +1 in
slot zero. The potential and the value of d(t_e) do not enter. -/
theorem originalNativeHeadTime_augmentation_read
    (E : CoefficientDifferential (k:=k) (gamma q)) (e : I) :
    let D := (E.differential.algebra e).pointed
    let x := (E.differential.pathChart e).single e [time e]
    let p : (gamma q).Path := ⟨e, [time e], ⟨rfl, trivial⟩⟩
    D.bar.d (D.products.prod D.h (D.base.f x)) 0 (test k I (Letter I J) (gamma q) p) = 1 := by
  let D := (E.differential.algebra e).pointed
  let x := (E.differential.pathChart e).single e [time e]
  let p : (gamma q).Path := ⟨e, [time e], ⟨rfl, trivial⟩⟩
  change D.bar.d (D.products.prod D.h (D.base.f x)) 0 (test k I (Letter I J) (gamma q) p) = 1
  rw [D.actualBarHeadH_d_slot_zero]
  have hm : D.mul D.e x = convolution (vertex e) x := by
    change (E.differential.algebra e).pointed.mul (vertex e) x = _
    rw [AlgebraData.mul_eq]
    all_goals rfl
  rw [hm]
  change chart.values (convolution (vertex (k:=k) (q:=gamma q) e) x) p = 1
  rw [CoefficientDifferential.coeff_mul]
  have he : chart.values (vertex (k:=k) (q:=gamma q) e) = atom (k:=k) (q:=gamma q) e [] := by
    rw [vertex, LinearEquiv.apply_symm_apply]
    all_goals
      funext w
      by_cases h : w.start = e ∧ w.arrows = []
      · simp [atom, h]
      · simp [atom, h]
  have ht : chart.values x = atom (k:=k) (q:=gamma q) e [time e] := by
    change (E.differential.pathChart e).values ((E.differential.pathChart e).single e [time e]) = _
    rw [PathChart.single, LinearEquiv.apply_symm_apply]
    all_goals
      funext w
      by_cases h : w.start = e ∧ w.arrows = [time e]
      · simp [atom, h]
      · simp [atom, h]
  rw [he, ht, originalCoefficientVertex_left, if_pos (show p.start = e from rfl)]
  simp [atom, p]

#print axioms originalNativeHeadTime_augmentation_read
end HigherReconstruction.PCDual.GZ.Literal
end
