import HigherReconstruction.HR42BoothCeConcreteStageUnionWordPair

/-! The original closed finite stages have the ordinary R-linear colimit
property in each degree. Descent uses the same representative quotient
and transition maps; no derived Ind comparison is asserted. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words

open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
universe u v

variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))

theorem boothActualCeStageCoordinate_linearColimit (n : ℕ)
    {T : Type v} [AddCommGroup T] [Module R T]
    (F : ∀ s : Finset (Sigma I), ↥(boothActualCeStageTerm R X B s n) →ₗ[R] T)
    (compatible : ∀ (s t : Finset (Sigma I))
      (h : boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t)
      (x : boothActualCeStageTerm R X B s n),
        F t ((boothActualCeStageChainInclusion R X B (s:=s) (t:=t) h).f n x) = F s x) :
    ∃! g : (I n →₀ R) →ₗ[R] T,
      ∀ (s : Finset (Sigma I)) (x : boothActualCeStageTerm R X B s n), g x.val = F s x := by
  let desc : boothActualCeStageUnion R X B n → T :=
    Quotient.lift (fun p : boothActualCeStageRepresentative R X B n => F p.1 p.2) (by
      intro x y rel
      change boothActualCeStageEventuallyEqual R X B n x y at rel
      obtain ⟨t,h,j,e⟩ := rel
      exact (compatible x.1 t h x.2).symm.trans
        ((congrArg (F t) e).trans (compatible y.1 t j y.2)))
  let seed (x : I n →₀ R) : Finset (Sigma I) := x.support.image (Sigma.mk n)
  let cell (x : I n →₀ R) : boothActualCeStageTerm R X B (seed x) n :=
    ⟨x,boothActualCeStageOfSupport R X B (seed x) n x (fun _ hi => hi)⟩
  let value (x : I n →₀ R) : T :=
    desc (boothActualCeStageUnionOf R X B n (seed x) (cell x))
  have read (s : Finset (Sigma I)) (x : boothActualCeStageTerm R X B s n) :
      value x.val = F s x := by
    have h := (boothActualCeStageUnionOf_eq_iff_coords R X B n
      (s:=seed x.val) (t:=s) (cell x.val) x).mpr rfl
    exact congrArg desc h
  let g : (I n →₀ R) →ₗ[R] T :=
    { toFun := value
      map_add' := by
        intro x y
        obtain ⟨t,hx,hy⟩ := boothActualCeStage_commonRefinement R X B (seed x) (seed y)
        let xt := (boothActualCeStageChainInclusion R X B (s:=seed x) (t:=t) hx).f n (cell x)
        let yt := (boothActualCeStageChainInclusion R X B (s:=seed y) (t:=t) hy).f n (cell y)
        calc
          value (x+y) = F t (xt+yt) := read t (xt+yt)
          _ = F t xt + F t yt := map_add (F t) xt yt
          _ = value x + value y := congrArg₂ (·+·) (read t xt).symm (read t yt).symm
      map_smul' := by
        intro r x
        calc
          value (r • x) = F (seed x) (r • cell x) := read (seed x) (r • cell x)
          _ = r • F (seed x) (cell x) := map_smul (F (seed x)) r (cell x)
          _ = r • value x := congrArg (fun v : T => r • v) (read (seed x) (cell x)).symm }
  refine ⟨g, read, ?_⟩
  intro g' hg'
  apply LinearMap.ext
  intro x
  exact (hg' (seed x) (cell x)).trans (read (seed x) (cell x)).symm

#print axioms boothActualCeStageCoordinate_linearColimit
end HigherReconstruction.PCTensor.Words
