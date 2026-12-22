import HigherReconstruction.OddRoofDRTargetCoBinaryWord

/-! On length two the adjacent ordered coderivation is exactly half
the displayed ordered bracket. This is the norm-correct restriction,
not the unscaled ordered subset-to-head formula. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetCoBinary
open Finset DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open Grid.Sym.Power.Slice (Cuts)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 110000

private def twoCut : Cuts 2 0 :=
  ⟨1,⟨by decide,by decide,by decide⟩⟩

private theorem twoCuts : (univ : Finset (Cuts 2 0)) = {twoCut} := by
  have h : Fintype.card (Cuts 2 0) ≤ 1 := by
    simpa only [Cuts,Nat.add_zero,Grid.Sym.fixed_size,Nat.choose_self] using le_rfl (a:=1)
  letI : Subsingleton (Cuts 2 0) := Fintype.card_le_one_iff_subsingleton.mp h
  ext i
  simp [Subsingleton.elim i twoCut]

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  (P : Palette k I) (W : ℕ)

theorem binary_one :
    binary (k:=k) P W 1 = (2:k)⁻¹ • TargetPair.Q₂ P W 0 := by
  refine TargetAction.tensor_ext (k:=k) (m:=2) (TargetAction.Degree P W)
      (Z:=TargetAction.OutTensor (k:=k) P W 1) ?_
  intro d x
  rw [LinearMap.smul_apply,binary_at,Fin.sum_univ_one,TargetPair.Q₂_at,twoCuts,sum_singleton]
  have h₁ : TargetUnary.sign k d ((0:Fin 1).castSucc) = 1 := by
    simp [TargetUnary.sign,Weight.χ]
  have h₂ : Weight.χ k (Grid.Sym.inversions d twoCut.val) = 1 := by
    rw [show twoCut.val = 1 from rfl,Grid.Sym.inversions_id]
    simp [Weight.χ]
  rw [h₁,h₂,one_smul,one_smul]
  apply congrArg ((2:k)⁻¹ • ·)
  apply congrArg (PiTensorProduct.tprod k)
  funext j
  rw [Subsingleton.elim j 0,siteWord,if_pos rfl]
  change bracketLetter P W (toLetter P W d x 0) (toLetter P W d x 1) =
    Fin.append (fun _ : Fin 1 => TargetPair.weaken P W 2 1 (by omega) (TargetPair.mixedPair P W twoCut d x))
      (fun i : Fin 0 => TargetPair.letter P W 1 (d (twoCut.val (Fin.natAdd 2 i))) (x (twoCut.val (Fin.natAdd 2 i))))
      (Fin.castAdd 0 (0:Fin 1))
  rw [Fin.append_left,bracketLetter]
  change TargetPair.weaken P W 2 1 (by omega)
    (TargetPair.graded P W 1 1 (TargetPair.letter P W 1 (d 0) (x 0))
      (TargetPair.letter P W 1 (d 1) (x 1))) = _
  rw [TargetPair.graded_at]
  rfl

#print axioms binary_one
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetCoBinary

