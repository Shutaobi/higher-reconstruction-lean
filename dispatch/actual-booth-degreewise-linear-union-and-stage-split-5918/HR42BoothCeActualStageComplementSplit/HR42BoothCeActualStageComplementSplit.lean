import HigherReconstruction.HR42BoothCeActualStageChainInclusion

/-! The exact degreewise complement to a native closed-stage inclusion is
supported on the outgoing cells absent from the incoming stage. This is
a linear splitting, not a splitting of differentials. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words

open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))

abbrev boothActualCeStageComplement (s t : Finset (Sigma I)) (n : ℕ) :
    Submodule R (I n →₀ R) :=
  Finsupp.supported R R
    (boothStageCells (boothActualCeStageCells R X B t) n \
      boothStageCells (boothActualCeStageCells R X B s) n)

private def boothActualCeStageComplementInclusion (s t : Finset (Sigma I)) (n : ℕ) :
    ↥(boothActualCeStageComplement R X B s t n) →ₗ[R] ↥(boothActualCeStageTerm R X B t n) :=
  Submodule.inclusion (Finsupp.supported_mono (fun _ h => h.1))

def boothActualCeStageComplementSplit {s t : Finset (Sigma I)}
    (h : boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t) (n : ℕ) :
    ↥(boothActualCeStageTerm R X B t n) ≃ₗ[R]
      (↥(boothActualCeStageTerm R X B s n) × ↥(boothActualCeStageComplement R X B s t n)) := by
  classical
  let S := boothStageCells (boothActualCeStageCells R X B s) n
  let T := boothStageCells (boothActualCeStageCells R X B t) n
  let V := T \ S
  let readS := (Finsupp.restrictDom R R S).comp (boothActualCeStageTerm R X B t n).subtype
  let readV := (Finsupp.restrictDom R R V).comp (boothActualCeStageTerm R X B t n).subtype
  let incS := (boothActualCeStageChainInclusion R X B (s:=s) (t:=t) h).f n
  let incV := boothActualCeStageComplementInclusion R X B s t n
  refine
    { toFun := fun x => (readS x,readV x)
      invFun := fun y => incS y.1 + incV y.2
      left_inv := ?_
      right_inv := ?_
      map_add' := fun x y => Prod.ext (map_add readS x y) (map_add readV x y)
      map_smul' := fun r x => Prod.ext (map_smul readS r x) (map_smul readV r x) }
  · intro x
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    change (if i ∈ S then x.val i else 0) + (if i ∈ V then x.val i else 0) = x.val i
    by_cases hS : i ∈ S
    · have hV : i ∉ V := fun z => z.2 hS
      simp only [if_pos hS,if_neg hV,add_zero]
    · by_cases hT : i ∈ T
      · have hV : i ∈ V := ⟨hT,hS⟩
        simp only [if_neg hS,if_pos hV,zero_add]
      · have hV : i ∉ V := fun z => hT z.1
        have hx : x.val i = 0 := (Finsupp.mem_supported' R x.val).mp x.property i hT
        simp only [if_neg hS,if_neg hV,zero_add,hx]
  · rintro ⟨x,y⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Finsupp.ext
      intro i
      change (if i ∈ S then x.val i + y.val i else 0) = x.val i
      by_cases hS : i ∈ S
      · have hV : i ∉ V := fun z => z.2 hS
        have hy : y.val i = 0 := (Finsupp.mem_supported' R y.val).mp y.property i hV
        simp only [if_pos hS,hy,add_zero]
      · have hx : x.val i = 0 := (Finsupp.mem_supported' R x.val).mp x.property i hS
        simp only [if_neg hS,hx]
    · apply Subtype.ext
      apply Finsupp.ext
      intro i
      change (if i ∈ V then x.val i + y.val i else 0) = y.val i
      by_cases hV : i ∈ V
      · have hx : x.val i = 0 := (Finsupp.mem_supported' R x.val).mp x.property i hV.2
        simp only [if_pos hV,hx,zero_add]
      · have hy : y.val i = 0 := (Finsupp.mem_supported' R y.val).mp y.property i hV
        simp only [if_neg hV,hy]

theorem boothActualCeStageComplementSplit_inclusion {s t : Finset (Sigma I)}
    (h : boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t)
    (n : ℕ) (x : boothActualCeStageTerm R X B s n) :
    boothActualCeStageComplementSplit R X B h n
        ((boothActualCeStageChainInclusion R X B (s:=s) (t:=t) h).f n x) = (x,0) := by
  let E := boothActualCeStageComplementSplit R X B h n
  let i := (boothActualCeStageChainInclusion R X B (s:=s) (t:=t) h).f n
  have he : E.symm (x,0) = i x := by
    change i x + boothActualCeStageComplementInclusion R X B s t n 0 = i x
    rw [map_zero,add_zero]
  exact (congrArg E he).symm.trans (E.apply_symm_apply (x,0))

#print axioms boothActualCeStageComplementSplit
#print axioms boothActualCeStageComplementSplit_inclusion
end HigherReconstruction.PCTensor.Words
