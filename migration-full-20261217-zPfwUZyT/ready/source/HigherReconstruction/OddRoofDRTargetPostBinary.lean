import HigherReconstruction.OddRoofDRTargetPostSubsets

/-! The ordered length-two read is exactly the core of the checked
target insertion at its sole pair. The invariant target projection
uses the single exterior factor 1/2. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetPost
open Finset DiscChart CutFactor
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open Grid.Sym.Power.Slice (Cuts)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000

private def soleTwo : Cuts 2 0 :=
  ⟨1,⟨by decide,by decide,by decide⟩⟩

private theorem allTwo : (univ : Finset (Cuts 2 0)) = {soleTwo} := by
  have e : Fintype.card (Cuts 2 0) ≤ 1 := by
    simpa only [Cuts,Nat.add_zero,Grid.Sym.fixed_size, Nat.choose_self] using (le_refl (1:ℕ))
  letI : Subsingleton (Cuts 2 0) := Fintype.card_le_one_iff_subsingleton.mp e
  ext τ
  simp [Subsingleton.elim τ soleTwo]

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] {P : Palette k I} {W : ℕ}
local notation "G₁" => TargetPair.G P W 1
local notation "Out₁" => Out P W

private theorem core_prepend_zero (z : Out₁) (v : Fin 0 → Out₁) :
    core (P:=P) (W:=W) (PiTensorProduct.tprod k (Fin.append (fun _ : Fin 1 => z) v)) = strip z := by
  rw [core,LinearMap.comp_apply,LinearEquiv.coe_coe,PiTensorProduct.subsingletonEquiv_apply_tprod]
  change strip ((Fin.append (fun _ : Fin 1 => z) v) (Fin.castAdd 0 (0:Fin 1))) = _
  rw [Fin.append_left]

theorem core_Q₂_binary (d : Fin 2 → ℤ) (x : ∀ i, G₁ (d i)) :
    core (P:=P) (W:=W) (TargetPair.Q₂ P W 0 (TargetAction.pure G₁ d x)) =
      Weight.χ k (d 0) • br P .even (d 0+1) (d 1+1) (x 0).val (x 1).val := by
  rw [TargetPair.Q₂_at,allTwo,sum_singleton]
  have hs : Weight.χ k (Grid.Sym.inversions d soleTwo.val) = 1 := by
    rw [show soleTwo.val = 1 from rfl,Grid.Sym.inversions_id]
    simp [Weight.χ]
  rw [hs,one_smul,core_prepend_zero]
  change strip ((TargetPair.weaken P W 2 1 (by omega)) (TargetPair.letter P W 2
    (d 0+d 1+1) (TargetPair.onGrade P W 1 1 (d 0) (d 1) (x 0) (x 1)))) = _
  rw [TargetPair.weaken_at P W 2 1 (by omega) (d 0+d 1+1)
    (TargetPair.onGrade P W 1 1 (d 0) (d 1) (x 0) (x 1)),TargetPair.letter,strip,DirectSum.toModule_lof]
  exact TargetPair.onGrade_at P W (x 0) (x 1)

theorem split_read_binary (d : Fin 2 → ℤ) (x : ∀ i, G₁ (d i)) :
    pairRead (OrderedSplit.out P W 1 1 (TargetAction.pure G₁ d x)) =
      Weight.χ k (d 0) • br P .even (d 0+1) (d 1+1) (x 0).val (x 1).val := by
  rw [OrderedSplit.out_homogeneous]
  refine pairRead_at _ _ (x 0) (x 1) ?_ ?_
  · simp only [TargetAction.pure,TargetPair.single,PiTensorProduct.subsingletonEquiv_apply_tprod]
    rfl
  · simp only [TargetAction.pure,TargetPair.single,PiTensorProduct.subsingletonEquiv_apply_tprod]
    rfl

theorem ordered_core :
    (core (P:=P) (W:=W)).comp (TargetPair.Q₂ P W 0) =
      pairRead.comp (OrderedSplit.out P W 1 1).toLinearMap := by
  apply TargetAction.tensor_ext
  intro d x
  change core (TargetPair.Q₂ P W 0 (TargetAction.pure G₁ d x)) =
    pairRead (OrderedSplit.out P W 1 1 (TargetAction.pure G₁ d x))
  rw [core_Q₂_binary,split_read_binary]

variable [CharZero k] {n : ℕ}
theorem half_post_actual (T : Series P W) (h : Swap T)
    (d r : Fin n → ℤ) (hr : ∀ i, 1 ≤ r i) (x : ∀ i, Piece k I W d r i) :
    (2:k)⁻¹ • core (TargetPair.Q₂ P W 0 (Mixed.assemble T r hr 2 (Mixed.pureInput r d x))) =
      (2:k)⁻¹ • ∑ s : Finset (Fin n), Shift.sign (fun i => (d i,(x i).val)) s •
        Shift.post T (part (fun i => (d i,(x i).val)) s) (part (fun i => (d i,(x i).val)) sᶜ) := by
  have e := LinearMap.congr_fun (ordered_core (P:=P) (W:=W))
    (Mixed.assemble T r hr 2 (Mixed.pureInput r d x))
  change core (TargetPair.Q₂ P W 0 (Mixed.assemble T r hr 2 (Mixed.pureInput r d x))) =
    pairRead (OrderedSplit.out P W 1 1 (Mixed.assemble T r hr 2 (Mixed.pureInput r d x))) at e
  rw [e]
  exact half_post T h d r hr x

#print axioms core_Q₂_binary
#print axioms split_read_binary
#print axioms ordered_core
#print axioms half_post_actual
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetPost

