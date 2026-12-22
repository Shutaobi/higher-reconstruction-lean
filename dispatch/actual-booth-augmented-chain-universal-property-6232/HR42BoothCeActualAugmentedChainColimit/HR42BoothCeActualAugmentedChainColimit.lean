import HigherReconstruction.HR42BoothCeActualDegreewiseLinearColimit

/-! The ordinary augmented chain universal property of the actual
finite stages. The differential and the retained Ae augmentation on
the coordinate union are those already read from the original bar. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
universe u v
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))

theorem boothActualCeStageCoordinate_jointExt (n : ℕ)
    {M : Type v} [AddCommGroup M] [Module R M]
    {f g : (I n →₀ R) →ₗ[R] M}
    (read : ∀ (s : Finset (Sigma I)) (x : boothActualCeStageTerm R X B s n),
      f x.val = g x.val) : f = g := by
  let P (s : Finset (Sigma I)) : ↥(boothActualCeStageTerm R X B s n) →ₗ[R] M :=
    f.comp (boothActualCeStageTerm R X B s n).subtype
  have hp (s t : Finset (Sigma I))
      (h : boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t)
      (x : boothActualCeStageTerm R X B s n) :
      P t ((boothActualCeStageChainInclusion R X B (s:=s) (t:=t) h).f n x) = P s x := rfl
  obtain ⟨z, _, uz⟩ := boothActualCeStageCoordinate_linearColimit R X B n P hp
  exact (uz f (fun _ _ => rfl)).trans (uz g (fun s x => (read s x).symm)).symm

variable {Y : ℕ → Type u} [∀ n, AddCommGroup (Y n)] [∀ n, Module R (Y n)]

theorem boothActualCeStageCoordinate_augmentedChainColimit
    (d : ∀ n, Y (n+1) →ₗ[R] Y n) (aug : Y 0 →ₗ[R] N R X)
    (F : ∀ s : Finset (Sigma I), CompletedBarAugmentedCone.ChainMap
      (fun n => ↥(boothActualCeStageTerm R X B s n)) Y (boothActualCeStageD R X B s) d)
    (compatible : ∀ (s t : Finset (Sigma I))
      (h : boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t)
      (n : ℕ) (x : boothActualCeStageTerm R X B s n),
      (F t).f n ((boothActualCeStageChainInclusion R X B (s:=s) (t:=t) h).f n x) = (F s).f n x)
    (sameAug : ∀ (s : Finset (Sigma I)) (x : boothActualCeStageTerm R X B s 0),
      aug ((F s).f 0 x) = boothActualCeStageAug R X B s x) :
    ∃! g : CompletedBarAugmentedCone.ChainMap
      (fun n => I n →₀ R) Y (boothCeCoordinateD R X B) d,
      (∀ (s : Finset (Sigma I)) (n : ℕ) (x : boothActualCeStageTerm R X B s n),
        g.f n x.val = (F s).f n x) ∧ aug.comp (g.f 0) = boothCeCoordinateAugmentation R X B := by
  have E (n : ℕ) : ∃ f : (I n →₀ R) →ₗ[R] Y n,
      ∀ (s : Finset (Sigma I)) (x : boothActualCeStageTerm R X B s n),
        f x.val = (F s).f n x := by
    obtain ⟨f, hf, _⟩ := boothActualCeStageCoordinate_linearColimit R X B n
      (fun s => (F s).f n) (fun s t h x => compatible s t h n x)
    exact ⟨f, hf⟩
  let G (n : ℕ) : (I n →₀ R) →ₗ[R] Y n := Classical.choose (E n)
  have read (n : ℕ) (s : Finset (Sigma I)) (x : boothActualCeStageTerm R X B s n) :
      G n x.val = (F s).f n x := Classical.choose_spec (E n) s x
  have square (n : ℕ) :
      (G n).comp (boothCeCoordinateD R X B n) = (d n).comp (G (n+1)) := by
    apply boothActualCeStageCoordinate_jointExt R X B (n+1)
    intro s x
    let y := boothActualCeStageD R X B s n x
    have hy : y.val = boothCeCoordinateD R X B n x.val :=
      boothStageRestrictedD_val R (boothCeCoordinateD R X B) s n x
    change G n (boothCeCoordinateD R X B n x.val) = d n (G (n+1) x.val)
    calc
      _ = G n y.val := congrArg (fun z : I n →₀ R => G n z) hy.symm
      _ = (F s).f n y := read n s y
      _ = d n ((F s).f (n+1) x) := (F s).comm n x
      _ = _ := congrArg (fun z : Y (n+1) => d n z) (read (n+1) s x).symm
  have augSquare : aug.comp (G 0) = boothCeCoordinateAugmentation R X B := by
    apply boothActualCeStageCoordinate_jointExt R X B 0
    intro s x
    change aug (G 0 x.val) = boothActualCeStageAug R X B s x
    exact (congrArg (fun z : Y 0 => aug z) (read 0 s x)).trans (sameAug s x)
  refine ⟨⟨G, fun n x =>
    congrArg (fun f : (I (n+1) →₀ R) →ₗ[R] Y n => f x) (square n)⟩,
    ⟨fun s n x => read n s x, augSquare⟩, ?_⟩
  intro g hg
  cases g with
  | mk components comm =>
    have e : components = G := by
      funext n
      apply boothActualCeStageCoordinate_jointExt R X B n
      intro s x
      exact (hg.1 s n x).trans (read n s x).symm
    subst components
    rfl

#print axioms boothActualCeStageCoordinate_jointExt
#print axioms boothActualCeStageCoordinate_augmentedChainColimit
end HigherReconstruction.PCTensor.Words
end
