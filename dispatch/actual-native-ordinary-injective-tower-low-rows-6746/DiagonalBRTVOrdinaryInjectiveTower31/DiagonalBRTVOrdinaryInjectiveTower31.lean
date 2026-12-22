import HigherReconstruction.PeifferExtTest
import Mathlib.Algebra.Exact

/-! Use the existing Peiffer coinduction embeddings and their actual
cokernels as a successor-indexed cochain tower. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.ExtTest
universe u
variable {A : Type u} [CommRing A]

def actualInjectiveTowerObject31 (k : Type u) [Field k] [Algebra k A]
    (Q : Object A) : ℕ → Object A
  | 0 => Q
  | n+1 => shiftObj k (actualInjectiveTowerObject31 k Q n)

variable (k : Type u) [Field k] [Algebra k A]

theorem actualInjectiveTowerObject_iterate31 (Q : Object A) (n : ℕ) :
    actualInjectiveTowerObject31 k Q n = (shiftObj k)^[n] Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change shiftObj k (actualInjectiveTowerObject31 k Q n) = (shiftObj k)^[n+1] Q
    rw [ih, Function.iterate_succ_apply']

abbrev actualInjectiveTowerEmbedding31 (Q : Object A) (n : ℕ) :
    Embedding A (actualInjectiveTowerObject31 k Q n).V :=
  inc k (actualInjectiveTowerObject31 k Q n)

def actualInjectiveTowerD31 (Q : Object A) (n : ℕ) :
    (actualInjectiveTowerEmbedding31 k Q n).J →ₗ[A]
      (actualInjectiveTowerEmbedding31 k Q (n+1)).J :=
  (actualInjectiveTowerEmbedding31 k Q (n+1)).ι.comp
    (actualInjectiveTowerEmbedding31 k Q n).π

theorem actualInjectiveTowerD_zero_iff31 (Q : Object A) (n : ℕ)
    (x : (actualInjectiveTowerEmbedding31 k Q n).J) :
    actualInjectiveTowerD31 k Q n x = 0 ↔ (actualInjectiveTowerEmbedding31 k Q n).π x = 0 := by
  let D := actualInjectiveTowerEmbedding31 k Q n
  let E := actualInjectiveTowerEmbedding31 k Q (n+1)
  change E.ι (D.π x) = 0 ↔ D.π x = 0
  constructor
  · intro h
    exact E.mono (h.trans (map_zero E.ι).symm)
  · intro h
    exact (congrArg E.ι h).trans (map_zero E.ι)

theorem actualInjectiveTowerD_sq31 (Q : Object A) (n : ℕ)
    (x : (actualInjectiveTowerEmbedding31 k Q n).J) :
    actualInjectiveTowerD31 k Q (n+1) (actualInjectiveTowerD31 k Q n x) = 0 :=
  (actualInjectiveTowerD_zero_iff31 k Q (n+1) _).mpr
    ((actualInjectiveTowerEmbedding31 k Q (n+1)).zero
      ((actualInjectiveTowerEmbedding31 k Q n).π x))

theorem actualInjectiveTowerAugmentation_exact31 (Q : Object A) :
    Function.Exact (actualInjectiveTowerEmbedding31 k Q 0).ι (actualInjectiveTowerD31 k Q 0) := by
  apply LinearMap.exact_iff.mpr
  ext x
  change actualInjectiveTowerD31 k Q 0 x = 0 ↔
    ∃ y, (actualInjectiveTowerEmbedding31 k Q 0).ι y = x
  exact (actualInjectiveTowerD_zero_iff31 k Q 0 x).trans
    ((actualInjectiveTowerEmbedding31 k Q 0).exact x)

theorem actualInjectiveTowerD_exact31 (Q : Object A) (n : ℕ) :
    Function.Exact (actualInjectiveTowerD31 k Q n) (actualInjectiveTowerD31 k Q (n+1)) := by
  apply LinearMap.exact_iff.mpr
  ext x
  change actualInjectiveTowerD31 k Q (n+1) x = 0 ↔ ∃ y, actualInjectiveTowerD31 k Q n y = x
  rw [actualInjectiveTowerD_zero_iff31 k Q (n+1)]
  let D := actualInjectiveTowerEmbedding31 k Q n
  let E := actualInjectiveTowerEmbedding31 k Q (n+1)
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := (E.exact x).mp hx
    obtain ⟨y, hy⟩ := (LinearMap.range D.ι).mkQ_surjective c
    exact ⟨y, (congrArg E.ι hy).trans hc⟩
  · rintro ⟨y, rfl⟩
    exact E.zero (D.π y)

#print axioms actualInjectiveTowerObject_iterate31
#print axioms actualInjectiveTowerD_sq31
#print axioms actualInjectiveTowerAugmentation_exact31
#print axioms actualInjectiveTowerD_exact31
end HigherReconstruction.FiniteQuotient.ExtTest
