import HigherReconstruction.OddRoofDRSingletonGrade

/-! The target unary part of the original projected equation, on the
literal assembled singleton rather than a flattened arbitrary array. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
open Finset
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  {P : Palette k I} {W n : ℕ}

theorem core_unary_single (p : ℤ) (v : TargetPair.G P W 1 p) :
    core (P:=P) (W:=W) (TargetUnary.targetUnary P W 1
      (PiTensorProduct.tprod k (fun _ : Fin 1 => TargetPair.letter P W 1 p v))) =
        dAt P .even (p+1) v.val := by
  have h : TargetUnary.targetUnary P W 1
      (PiTensorProduct.tprod k (fun _ : Fin 1 => TargetPair.letter P W 1 p v)) =
        PiTensorProduct.tprod k
          (fun _ : Fin 1 => TargetPair.letter P W 1 (p+1) (TargetUnary.targetD P W p v)) := by
    have H := TargetUnary.target_at_pure P W (fun _ : Fin 1 => p) (fun _ : Fin 1 => v)
    change TargetUnary.targetUnary P W 1
      (PiTensorProduct.tprod k (fun _ : Fin 1 => TargetPair.letter P W 1 p v)) = _ at H
    rw [H,Fin.sum_univ_one]
    have hsign : TargetUnary.sign k (fun _ : Fin 1 => p) 0 = 1 := by
      simp [TargetUnary.sign,Weight.χ]
    rw [hsign,one_smul]
    congr 1
    funext j
    rw [show j = 0 from Subsingleton.elim _ _]
    rfl
  rw [h,core,LinearMap.comp_apply,LinearEquiv.coe_coe,PiTensorProduct.subsingletonEquiv_apply_tprod]
  change strip (P:=P) (W:=W)
    (DirectSum.lof k ℤ _ (p+1) (TargetUnary.targetD P W p v)) = _
  rw [strip,DirectSum.toModule_lof]
  rfl

theorem target_unary_read (T : Series P W) (h : Swap T) (hn : 0<n)
    (degree rate : Fin n → ℤ) (hr : ∀ i, 1 ≤ rate i) (x : ∀ i, Piece k I W degree rate i) :
    core (P:=P) (W:=W) (TargetUnary.targetUnary P W 1
      (Mixed.assemble T rate hr 1 (Mixed.pureInput rate degree x))) =
        dAt P .even (Shift.D (words degree rate x)+1) (eval T (words degree rate x)) := by
  rw [Mixed.assemble_at]
  obtain ⟨v,hv,hvalue⟩ := singleton_taylor T degree rate hr x h hn
  have he : component T degree rate hr 1 (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (fun _ : Fin 1 => TargetPair.letter P W 1 (∑ i, degree i) v) := by
    apply (TargetPair.single P W).injective
    rw [hv,TargetPair.single,PiTensorProduct.subsingletonEquiv_apply_tprod]
  rw [he,core_unary_single,hvalue]
  simp only [words,Shift.D_fn]

#print axioms core_unary_single
#print axioms target_unary_read
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
