import HigherReconstruction.HR42BoothCeEventualFiniteWordPair

/-! Concrete degreewise representatives of the union of these actual
closed finite stages. Equality after a common native transition is
effective on the original Finsupp coordinates. The natural read is
into the original word quotient and its differential, not a
construction of an abstract filtered colimit or an Ind-category. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))
    (n : ℕ)

abbrev boothActualCeStageRepresentative :=
  Sigma (fun s : Finset (Sigma I) => ↥(boothActualCeStageTerm R X B s n))

def boothActualCeStageEventuallyEqual
    (x y : boothActualCeStageRepresentative R X B n) : Prop :=
  ∃ v : Finset (Sigma I),
    ∃ h : boothActualCeStageCells R X B x.1 ⊆ boothActualCeStageCells R X B v,
    ∃ j : boothActualCeStageCells R X B y.1 ⊆ boothActualCeStageCells R X B v,
      (boothActualCeStageChainInclusion R X B (s:=x.1) (t:=v) h).f n x.2 =
        (boothActualCeStageChainInclusion R X B (s:=y.1) (t:=v) j).f n y.2

theorem boothActualCeStageEventuallyEqual_coords
    (x y : boothActualCeStageRepresentative R X B n) :
    boothActualCeStageEventuallyEqual R X B n x y ↔ x.2.val = y.2.val := by
  constructor
  · rintro ⟨v, h, j, e⟩
    exact congrArg (fun w : boothActualCeStageTerm R X B v n => w.val) e
  · intro e
    obtain ⟨v, h, j⟩ := boothActualCeStage_commonRefinement R X B x.1 y.1
    exact ⟨v, h, j, Subtype.ext e⟩

def boothActualCeStageSetoid : Setoid (boothActualCeStageRepresentative R X B n) where
  r := boothActualCeStageEventuallyEqual R X B n
  iseqv := by
    constructor
    · intro x
      exact (boothActualCeStageEventuallyEqual_coords R X B n x x).mpr rfl
    · intro x y h
      exact (boothActualCeStageEventuallyEqual_coords R X B n y x).mpr
        ((boothActualCeStageEventuallyEqual_coords R X B n x y).mp h).symm
    · intro x y z h j
      exact (boothActualCeStageEventuallyEqual_coords R X B n x z).mpr
        (((boothActualCeStageEventuallyEqual_coords R X B n x y).mp h).trans
          ((boothActualCeStageEventuallyEqual_coords R X B n y z).mp j))

abbrev boothActualCeStageUnion := Quotient (boothActualCeStageSetoid R X B n)

def boothActualCeStageUnionOf (s : Finset (Sigma I)) (x : boothActualCeStageTerm R X B s n) :
    boothActualCeStageUnion R X B n :=
  Quotient.mk (boothActualCeStageSetoid R X B n) ⟨s,x⟩

theorem boothActualCeStageUnionOf_eq_iff_coords {s t : Finset (Sigma I)}
    (x : boothActualCeStageTerm R X B s n) (y : boothActualCeStageTerm R X B t n) :
    boothActualCeStageUnionOf R X B n s x = boothActualCeStageUnionOf R X B n t y ↔ x.val = y.val := by
  constructor
  · intro h
    exact (boothActualCeStageEventuallyEqual_coords R X B n ⟨s,x⟩ ⟨t,y⟩).mp (Quotient.exact h)
  · intro h
    exact Quotient.sound ((boothActualCeStageEventuallyEqual_coords R X B n ⟨s,x⟩ ⟨t,y⟩).mpr h)

theorem boothActualCeStageUnionOf_chainCompose
    {s t v : Finset (Sigma I)}
    (h : boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t)
    (j : boothActualCeStageCells R X B t ⊆ boothActualCeStageCells R X B v)
    (x : boothActualCeStageTerm R X B s n) :
    boothActualCeStageUnionOf R X B n v
      ((boothActualCeStageChainCompose R X B (s:=s) (t:=t) (v:=v) h j).f n x) =
        boothActualCeStageUnionOf R X B n s x := by
  let F := boothActualCeStageChainCompose R X B (s:=s) (t:=t) (v:=v) h j
  let G := boothActualCeStageChainInclusion R X B (s:=s) (t:=v) (fun _ hi => j (h hi))
  have e : F = G := boothActualCeStageChainCompose_eq_inclusion R X B (s:=s) (t:=t) (v:=v) h j
  let read (P : CompletedBarAugmentedCone.ChainMap
      (fun i => ↥(boothActualCeStageTerm R X B s i))
      (fun i => ↥(boothActualCeStageTerm R X B v i))
      (boothActualCeStageD R X B s) (boothActualCeStageD R X B v)) : I n →₀ R :=
    (P.f n x).val
  exact (boothActualCeStageUnionOf_eq_iff_coords R X B n (F.f n x) x).mpr
    (congrArg read e)

def boothActualCeStageUnionWordPair : boothActualCeStageUnion R X B n → X.Q × X.Q :=
  Quotient.lift (fun x : boothActualCeStageRepresentative R X B n =>
    boothActualCeStageWordPair R X B x.1 n x.2) (by
      intro x y r
      change boothActualCeStageEventuallyEqual R X B n x y at r
      obtain ⟨v, h, j, e⟩ := r
      exact (boothActualCeStageWordPair_chainInclusion R X B (s:=x.1) (t:=v) h n x.2).symm.trans
        ((congrArg (boothActualCeStageWordPair R X B v n) e).trans
          (boothActualCeStageWordPair_chainInclusion R X B (s:=y.1) (t:=v) j n y.2)))

theorem boothActualCeStageUnionWordPair_injective (hc : Function.Bijective (scalar R X)) :
    Function.Injective (boothActualCeStageUnionWordPair R X B n) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b e
  change boothActualCeStageWordPair R X B a.1 n a.2 =
    boothActualCeStageWordPair R X B b.1 n b.2 at e
  apply Quotient.sound
  apply (boothActualCeStageEventuallyEqual_coords R X B n a b).mpr
  apply (boothCePrefixCoordinates R X B n).symm.injective
  apply boothCePositiveRead_injective R X hc n
  apply Subtype.ext
  exact congrArg Prod.fst e

theorem boothActualCeStageUnionWordPair_realizes
    (hc : Function.Bijective (scalar R X)) (z : ↥(X.piece (n+1) ⊓ boothCeRightFixed X)) :
    ∃ x : boothActualCeStageUnion R X B n, boothActualCeStageUnionWordPair R X B n x = (z.val, X.d z.val) := by
  obtain ⟨t, _, hw⟩ := boothActualCeStage_eventualFiniteWordPair R X B hc ∅
    (A:=PUnit.{u+1}) (fun _ => n) (fun _ => z)
  obtain ⟨x, hx⟩ := hw PUnit.unit
  have h : boothActualCeStageCells R X B t ⊆ boothActualCeStageCells R X B t := fun _ hi => hi
  let y := (boothActualCeStageChainInclusion R X B (s:=t) (t:=t) h).f n x
  exact ⟨boothActualCeStageUnionOf R X B n t y, hx t h⟩

#print axioms boothActualCeStageEventuallyEqual_coords
#print axioms boothActualCeStageUnionOf_eq_iff_coords
#print axioms boothActualCeStageUnionOf_chainCompose
#print axioms boothActualCeStageUnionWordPair_injective
#print axioms boothActualCeStageUnionWordPair_realizes
end HigherReconstruction.PCTensor.Words
end
