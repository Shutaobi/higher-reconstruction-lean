import HigherReconstruction.GZLiteralChart
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
universe u
variable {I J : Type u} [Fintype I] [Fintype J] (q : GradedQuiver I J)

def wordsAt (J : Type u) [Fintype J] : ℕ → Finset (List J)
  | 0 => {[]}
  | n+1 => insert [] (Finset.univ.biUnion fun a => (wordsAt J n).image (List.cons a))

theorem wordsAt_spec (w : List J) (n : ℕ) : w ∈ wordsAt J n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [wordsAt]
  | succ n ih =>
    cases w with
    | nil => simp [wordsAt]
    | cons a t =>
      simp [wordsAt,ih]

abbrev Short (n : ℕ) := {p : q.Path // p.arrows.length ≤ n}

def shortEmbed (n : ℕ) : Short q n ↪ I × ↥(wordsAt J n) where
  toFun p := ⟨p.val.start,⟨p.val.arrows,(wordsAt_spec p.val.arrows n).mpr p.property⟩⟩
  inj' := by
    rintro ⟨⟨i,s,hs⟩,hi⟩ ⟨⟨j,t,ht⟩,hj⟩ h
    obtain rfl := congrArg Prod.fst h
    obtain rfl := congrArg (fun x : I × ↥(wordsAt J n) => x.2.val) h
    rfl

theorem finite_short (n : ℕ) : Finite (Short q n) :=
  Finite.of_injective (shortEmbed q n) (shortEmbed q n).injective

variable {k : Type u} [Field k]

def reduce (n : ℕ) : (q.Path → k) →ₗ[k] Short q n → k :=
  LinearMap.pi fun p => LinearMap.proj p.val

omit [Fintype I] [Fintype J] in
theorem reduce_surj (n : ℕ) : Function.Surjective (reduce (k:=k) q n) := by
  intro x
  refine ⟨fun p => if h : p.arrows.length ≤ n then x ⟨p,h⟩ else 0,?_⟩
  funext p
  exact dif_pos p.property

theorem finite_jet (n : ℕ) : FiniteDimensional k (Short q n → k) := by
  letI := finite_short q n
  letI := Fintype.ofFinite (Short q n)
  infer_instance

omit [Fintype I] [Fintype J] in
theorem complete_coefficients (x : ∀ n, Short q n → k)
    (coh : ∀ (m n : ℕ) (p : q.Path) (hm : p.arrows.length ≤ m) (hn : p.arrows.length ≤ n),
      x m ⟨p,hm⟩ = x n ⟨p,hn⟩) :
    ∃! f : q.Path → k, ∀ n, reduce q n f = x n := by
  refine ⟨fun p => x p.arrows.length ⟨p,le_rfl⟩,?_ ,?_⟩
  · intro n; funext p
    exact coh p.val.arrows.length n p.val le_rfl p.property
  · intro y hy
    funext p
    exact congrFun (hy p.arrows.length) ⟨p,le_rfl⟩

#print axioms finite_jet
#print axioms complete_coefficients
end HigherReconstruction.PCDual.GZ.Literal

