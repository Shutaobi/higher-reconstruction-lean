import HigherReconstruction.DiagonalBRTVActualQuartetShrinkInclQuasi31

/-! Choose seeds from the original classes themselves. The chosen
evaluation is the literal closed quotient representative, so the
actual inclusion is a quasi on every grade with no further
coverage assumption on the generated image. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
open DiagonalClasses (H cycles cls cls_pick pick)
universe u
variable {k : Type u} [Field k]
variable {O : QuartetShrinkVertex31 → Type u}
variable {l : O .word → O .common} {r : O .projective → O .common}
variable (T : ∀ v, Table.{u,u+1,u} k (O v))
variable (smallH : ∀ v A B n, Small.{u} (H ((T v).hom A B) n))

abbrev CohomSeed31 (v : QuartetShrinkVertex31) (A B : O v) (n : ℤ) : Type u :=
  letI := smallH v A B n
  Shrink.{u} (H ((T v).hom A B) n)

def showSeedClass31 {v A B n} (x : CohomSeed31 T smallH v A B n) : H ((T v).hom A B) n :=
  letI := smallH v A B n
  (equivShrink (H ((T v).hom A B) n)).symm x

def codeClass31 {v A B n} (x : H ((T v).hom A B) n) : CohomSeed31 T smallH v A B n :=
  letI := smallH v A B n
  equivShrink (H ((T v).hom A B) n) x

theorem showSeedClass_code31 {v A B n} (x : H ((T v).hom A B) n) :
    showSeedClass31 T smallH (codeClass31 T smallH x) = x := by
  letI := smallH v A B n
  exact (equivShrink (H ((T v).hom A B) n)).symm_apply_apply x

variable (w : Table.StrictConeFunctor31 (T .word) (T .common) l)
variable (p : Table.StrictConeFunctor31 (T .projective) (T .common) r)

def ofCohomSeeds31 : ActualQuartetShrinkInputs31.{u,u+1} k O (CohomSeed31 T smallH) l r where
  tab := T
  wordMap := w
  projectiveMap := p
  seed := fun {v A B n} x => (pick ((T v).hom A B) n (showSeedClass31 T smallH x)).val

theorem ofCohomSeeds_hits31 (v : QuartetShrinkVertex31) (A B : O v) :
    (ofCohomSeeds31 T smallH w p).ImageHitsCohomology31 v A B := by
  intro n z
  let D := ofCohomSeeds31 T smallH w p
  let C := (T v).hom A B
  let x : cycles C n := pick C n z
  let s := codeClass31 T smallH z
  have hs : D.seed s = x.val :=
    congrArg (fun h : H C n => (pick C n h).val) (showSeedClass_code31 T smallH z)
  refine ⟨x,?_,cls_pick z⟩
  rw [← hs]
  exact D.image31_seed s

theorem ofCohomSeeds_incl_quasi31 (v : QuartetShrinkVertex31) (A B : O v) :
    DiagonalTower.Quasi ((ofCohomSeeds31 T smallH w p).shrunkLiftedIncl31 v A B) :=
  (ofCohomSeeds31 T smallH w p).shrunkLiftedIncl_quasi31 v A B (ofCohomSeeds_hits31 T smallH w p v A B)

#print axioms ofCohomSeeds_hits31
#print axioms ofCohomSeeds_incl_quasi31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
end
