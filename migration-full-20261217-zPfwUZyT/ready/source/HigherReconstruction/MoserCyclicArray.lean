
import HigherReconstruction.MoserCyclicComplete
import HigherReconstruction.GZLiteralFiniteCut
noncomputable section
namespace HigherReconstruction.Moser.CyclicComplete
open InverseLimit PCTensor Topology Filter
open scoped Classical BigOperators
universe u
variable {k X : Type u} [Field k] (w : X → ℕ)

def coeffArray : Words (k:=k) w →ₗ[k] (List X → k) where
  toFun x u := x.val (wt w u) u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coeffArray_injective : Function.Injective (coeffArray (k:=k) w) := by
  intro x y e
  apply Subtype.ext
  funext n
  ext u
  by_cases h : wt w u = n
  · subst n
    exact congrFun e u
  · rw [homogeneous_support (x.property n) h,homogeneous_support (y.property n) h]

variable [Fintype X]
variable (pos : ∀ i, 0 < w i)

def weightWords (n : ℕ) : Finset (List X) :=
  (PCDual.GZ.Literal.wordsAt X n).filter fun u => wt w u = n

include pos in
theorem mem_weightWords (n : ℕ) (u : List X) : u ∈ weightWords w n ↔ wt w u = n := by
  rw [weightWords,Finset.mem_filter,PCDual.GZ.Literal.wordsAt_spec]
  exact ⟨And.right,fun h => ⟨h ▸ wt_lower pos u,h⟩⟩

def fromArrayPiece (n : ℕ) (f : List X → k) : Poly k X :=
  ∑ u ∈ weightWords w n, f u • word k u

include pos in
theorem fromArrayPiece_eval (n : ℕ) (f : List X → k) (u : List X) :
    fromArrayPiece w n f u = if wt w u = n then f u else 0 := by
  rw [fromArrayPiece,Finsupp.finset_sum_apply]
  by_cases h : wt w u = n
  · rw [Finset.sum_eq_single_of_mem u ((mem_weightWords w pos n u).mpr h)]
    · simp [h,word]
    · intro a _ ha
      simp [word,ha]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro a ha
    have he : a ≠ u := fun e => h (e ▸ (mem_weightWords w pos n a).mp ha)
    simp [word,he]

def fromArray (f : List X → k) : Words (k:=k) w :=
  ⟨fun n => fromArrayPiece w n f, fun n =>
    Submodule.sum_mem _ (fun u hu => (homogeneous k w n).smul_mem _ (word_mem _ _ ((mem_weightWords w pos n u).mp hu)))⟩

include pos in
theorem array_roundtrip (f : List X → k) : coeffArray w (fromArray w pos f) = f := by
  funext u
  change fromArrayPiece w (wt w u) f u = f u
  rw [fromArrayPiece_eval w pos,if_pos rfl]

def completedWordArray : Words (k:=k) w ≃ₗ[k] (List X → k) :=
  LinearEquiv.ofBijective (coeffArray w) ⟨coeffArray_injective w,fun f => ⟨fromArray w pos f,array_roundtrip w pos f⟩⟩

def arrayTopology : TopologicalSpace (List X → k) :=
  pointTopology (fun f u => f u)

omit [Fintype X] in
theorem array_continuous :
    @Continuous _ _ (wordsTopology (k:=k) w) (arrayTopology (k:=k) (X:=X)) (coeffArray w) :=
  point_factor _ _ _ fun u => ⟨wt w u,fun z : Poly k X => z u,fun _ => rfl⟩

include pos in
theorem fromArray_continuous :
    @Continuous _ _ (arrayTopology (k:=k) (X:=X)) (wordsTopology (k:=k) w) (fromArray w pos) := by
  apply continuous_point (fun x : Words (k:=k) w => x.val)
  intro n
  let A := ↥(weightWords w n)
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := discreteTopology_bot _
  letI : TopologicalSpace (Poly k X) := ⊥
  letI : TopologicalSpace (List X → k) := arrayTopology
  let f : (List X → k) → (A → k) := fun x u => x u.val
  have H : Continuous f := continuous_pi fun u =>
    point_continuous (fun z : List X → k => z) u.val
  let F : (A → k) → Poly k X := fun z => ∑ u : A, z u • word k u.val
  have he : (fun x => (fromArray w pos x).val n) = F ∘ f := by
    funext x
    change ∑ u ∈ weightWords w n, x u • word k u = ∑ u : A, x u.val • word k u.val
    exact (Finset.sum_attach (weightWords w n) (fun u => x u • word k u)).symm
  rw [he]
  exact (continuous_of_discreteTopology (f:=F)).comp H

#print axioms completedWordArray
#print axioms fromArray_continuous
end HigherReconstruction.Moser.CyclicComplete

