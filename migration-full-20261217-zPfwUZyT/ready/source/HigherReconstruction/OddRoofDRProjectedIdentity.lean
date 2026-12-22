import HigherReconstruction.OddRoofDRTargetUnaryRead
import HigherReconstruction.OddRoofDRTargetPostBinary
import HigherReconstruction.OddRoofDRSourcePreRead

/-! Literal length-one projection of the original filtered equation,
for every input arity at least two, on the actual mixed graded source.
This does not claim the full graded coderivation equality. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
open Finset
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct DirectSum Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {P : Palette k I} {W : ℕ}

theorem literal_core_equation (T : Series P W) (o : Weight.Labels I)
    (hEq : T.Equation o) (hSwap : Swap T) (n : ℕ) :
    (core (P:=P) (W:=W)).comp ((TargetUnary.targetUnary P W 1).comp
        (Mixed.assemble T (fun _ : Fin (2+n) => 1) (fun _ => le_rfl) 1)) +
      (2:k)⁻¹ • (core (P:=P) (W:=W)).comp ((TargetPair.Q₂ P W 0).comp
        (Mixed.assemble T (fun _ : Fin (2+n) => 1) (fun _ => le_rfl) 2)) =
    (Mixed.totalTaylor T (fun _ : Fin (1+n) => 1) (fun _ => le_rfl)).comp
      (SourcePair.Q₂ o n) := by
  apply Mixed.mixed_ext
  intro d x
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply]
  have hm : 0 < 2+n := by omega
  rw [target_unary_read T hSwap hm,TargetPost.half_post_actual T hSwap]
  let g : Fin (2+n) → Letter k I := fun i => (d i,(x i).val)
  have hx : Shift.admissible W (List.ofFn g) := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact (x i).property
  have H := ((Shift.core_iff T o).mpr hEq) g hx
  have pre := SourcePair.Q₂_pre T o d x
  change (Mixed.totalTaylor T (fun _ : Fin (1+n) => 1) (fun _ => le_rfl))
      (SourcePair.Q₂ o n (Mixed.pureInput (fun _ : Fin (2+n) => 1) d x)) =
        ∑ s : Finset (Fin (2+n)), Shift.sign g s • Shift.pre T o (part g s) (part g sᶜ) at pre
  rw [pre]
  exact H

omit [CharZero k] in
private theorem post_empty_left (T : Series P W) (v : Word k I) :
    Shift.post T [] v = 0 := by
  unfold Shift.post
  rw [show eval T [] = 0 from T.zero]
  change Weight.χ k _ • bracket (wt false P.g) _ _ 0 _ = _
  rw [← bracketL_eval,map_zero,LinearMap.zero_apply,smul_zero]

omit [CharZero k] in
private theorem post_empty_right (T : Series P W) (u : Word k I) :
    Shift.post T u [] = 0 := by
  unfold Shift.post
  rw [show eval T [] = 0 from T.zero]
  change Weight.χ k _ • bracket (wt false P.g) _ _ _ 0 = _
  rw [← bracketL_eval,map_zero,smul_zero]

theorem literal_core_unary (T : Series P W) (o : Weight.Labels I) (hEq : T.Equation o)
    (hSwap : Swap T) :
    (core (P:=P) (W:=W)).comp ((TargetUnary.targetUnary P W 1).comp
        (Mixed.assemble T (fun _ : Fin 1 => 1) (fun _ => le_rfl) 1)) = 0 := by
  apply Mixed.mixed_ext
  intro d x
  simp only [LinearMap.comp_apply,LinearMap.zero_apply]
  rw [target_unary_read T hSwap (by decide)]
  let g : Fin 1 → Letter k I := fun i => (d i,(x i).val)
  have hg : Shift.admissible W (List.ofFn g) := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact (x i).property
  have H := ((Shift.core_iff T o).mpr hEq) g hg
  have part_one (s : Finset (Fin 1)) : part g s = if (0:Fin 1) ∈ s then [g 0] else [] := by
    unfold part
    rw [show List.finRange 1 = [0] by decide]
    by_cases i : (0:Fin 1) ∈ s <;> simp [i]
  have pre_zero : (∑ s : Finset (Fin 1), Shift.sign g s • Shift.pre T o (part g s) (part g sᶜ)) = 0 := by
    apply sum_eq_zero
    intro s _
    rw [part_one s]
    by_cases i : (0:Fin 1) ∈ s <;> simp [i,Shift.pre]
  have post_zero : (∑ s : Finset (Fin 1), Shift.sign g s • Shift.post T (part g s) (part g sᶜ)) = 0 := by
    apply sum_eq_zero
    intro s _
    by_cases i : (0:Fin 1) ∈ s
    · have e : ¬ (0:Fin 1) ∈ sᶜ := by simpa using i
      rw [part_one sᶜ,if_neg e,post_empty_right,smul_zero]
    · rw [part_one s,if_neg i,post_empty_left,smul_zero]
  unfold Shift.identityAt at H
  rw [pre_zero,post_zero,smul_zero,add_zero] at H
  exact H

theorem literal_core_empty (T : Series P W) :
    (core (P:=P) (W:=W)).comp ((TargetUnary.targetUnary P W 1).comp
        (Mixed.assemble T (fun _ : Fin 0 => 1) (fun _ => le_rfl) 1)) = 0 := by
  rw [Mixed.no_long T (fun _ : Fin 0 => 1) (fun _ => le_rfl) 1 (by decide)]
  simp

#print axioms literal_core_equation
#print axioms literal_core_unary
#print axioms literal_core_empty
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
