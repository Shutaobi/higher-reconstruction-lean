import HigherReconstruction.HHBCSourceAdjacent
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
open Collector TargetAction
open DiscChart Grid.Sym Grid.Sym.Power.Slice
open scoped TensorProduct Classical
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] {W n : ℕ}
set_option maxHeartbeats 1300000
local notation "B" => Mixed.Grade k I W 1
local notation "T" => S k I W 1
local notation "P" => Sigma B
local notation "consAt" => Grid.Sym.Power.Slice.prepend

def packedTensor {m : ℕ} (x : Fin m → P) : T m :=
    TargetAction.pure B (fun i => (x i).1) (fun i => (x i).2)

def binaryHead (o : Weight.Labels I) (x y : P) : P :=
    ⟨x.1+y.1+1, ⟨(onGrade o 1 1 x.1 y.1 x.2 y.2).val,
      Weight.space_mono (by omega : (1:ℤ) ≤ 1+1)
        (onGrade o 1 1 x.1 y.1 x.2 y.2).property⟩⟩

omit [Fintype I] in
theorem packed_act {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m → P) :
    act B π (packedTensor x) =
      Weight.χ k (inversions (fun i => (x i).1) π) • packedTensor (x ∘ π) :=
  TargetAction.act_at B π (fun i => (x i).1) (fun i => (x i).2)

theorem contracted_packed (o : Weight.Labels I) (x : Fin (2+n) → P) :
    contracted o n (packedTensor x) =
      packedTensor (consAt (binaryHead o (x (Fin.castAdd n 0)) (x (Fin.castAdd n 1)))
        (right x)) := by
  unfold packedTensor TargetAction.pure
  rw [contracted_at]
  simp only [TargetAction.letter]
  congr 1
  funext j
  let b₀ := binaryHead o (x (Fin.castAdd n 0)) (x (Fin.castAdd n 1))
  let l : P → V (k:=k) (I:=I) (W:=W) 1 := fun z => letter (k:=k) B z.1 z.2
  refine Fin.addCases ?_ ?_ j
  · intro i
    rw [Fin.append_left]
    change _ = l (consAt b₀ (right x) (Fin.castAdd n i))
    have eq : consAt b₀ (right x) (Fin.castAdd n i) = b₀ :=
      congrFun (prefix_left b₀ (right x)) i
    rw [eq]
    change weaken 2 1 _ (graded o 1 1 (Mixed.includeGrade 1 _ _) (Mixed.includeGrade 1 _ _)) = _
    rw [graded_at]
    exact weaken_at 2 1 (by omega) _ _
  · intro i
    rw [Fin.append_right]
    change l (right x i) = l (consAt b₀ (right x) (Fin.natAdd 1 i))
    exact congrArg l (congrFun (prefix_right b₀ (right x)) i).symm

theorem adjacent_packed (o : Weight.Labels I) (j : Fin (1+n)) (x : Fin (2+n) → P) :
    adjacentSlot o j (packedTensor x) =
      Weight.χ k (∑ i : Fin n, if i.val < j.val then (eraseAt 2 j x i).1 else 0) •
        packedTensor (replaceAt 2 j x (binaryHead o (blockAt 2 j x 0) (blockAt 2 j x 1))) := by
  rw [adjacentSlot,LinearMap.comp_apply,LinearMap.comp_apply,packed_act,map_smul,
    contracted_packed,map_smul,packed_act,smul_smul]
  let d := fun i => (x i).1
  let p := blockAt 2 j d 0 + blockAt 2 j d 1
  have h : (fun i => (consAt (binaryHead o ((x ∘ spin 2 j) (Fin.castAdd n 0))
      ((x ∘ spin 2 j) (Fin.castAdd n 1))) (right (x ∘ spin 2 j)) i).1) =
      consAt (p+1) (eraseAt 2 j d) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro v
      simp only [Grid.Sym.Power.Slice.prepend,Fin.append_left,binaryHead]
      rfl
    · intro v
      simp only [Grid.Sym.Power.Slice.prepend,Fin.append_right]
      rfl
  rw [h,slot_sign]
  rfl

#print axioms contracted_packed
#print axioms adjacent_packed
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
end
