import HigherReconstruction.HR67GZVertexBalancedOuter
import HigherReconstruction.HR67GZAugmentedLengthPaths

/-! At one genuine original word junction, the two outer vertex actions
are precisely the start and finish actions on the assembled path. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg
open scoped Classical TensorProduct
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

abbrev OriginalLengthWord (n : ℕ) := {p : q.Path // p.arrows.length = n}

def originalWordStart (n : ℕ) (p : OriginalLengthWord q n) : I := p.val.start

def originalWordFinish (n : ℕ) (p : OriginalLengthWord q n) : I :=
  finish q p.val.start p.val.arrows

abbrev OriginalWordJunction (n : ℕ) := MatchingEndpointPair q.dst (originalWordStart q n)

def originalPrependAtJunction (n : ℕ) (p : OriginalWordJunction q n) :
    OriginalLengthWord q (n+1) := by
  have h : q.dst p.val.1 = p.val.2.val.start := p.property
  have hc : q.Composable (q.dst p.val.1) p.val.2.val.arrows := h.symm ▸ p.val.2.val.valid
  exact ⟨⟨q.src p.val.1, p.val.1 :: p.val.2.val.arrows, ⟨rfl, hc⟩⟩,
    congrArg Nat.succ p.val.2.property⟩

theorem originalPrependAtJunction_start (n : ℕ) (p : OriginalWordJunction q n) :
    (originalPrependAtJunction q n p).val.start = q.src p.val.1 := rfl

theorem originalPrependAtJunction_finish (n : ℕ) (p : OriginalWordJunction q n) :
    finish q (originalPrependAtJunction q n p).val.start (originalPrependAtJunction q n p).val.arrows =
      originalWordFinish q n p.val.2 := by
  have h : q.dst p.val.1 = p.val.2.val.start := p.property
  change finish q (q.dst p.val.1) p.val.2.val.arrows = finish q p.val.2.val.start p.val.2.val.arrows
  rw [h]

theorem originalJunctionRead_source_action (n : ℕ) (s : I → k) :
    letI := endpointModule (k:=k) q.dst
    letI := endpointModule (k:=k) (originalWordStart q n)
    ∀ (z : (J → k) ⊗[I → k] (OriginalLengthWord q n → k)) (p : OriginalWordJunction q n),
      matchingEndpointTensorRead (k:=k) q.dst (originalWordStart q n)
        (matchingTensorOuterLeft q.dst (originalWordStart q n) q.src s z) p =
      s ((originalPrependAtJunction q n p).val.start) *
        matchingEndpointTensorRead (k:=k) q.dst (originalWordStart q n) z p := by
  letI : Module (I → k) (J → k) := endpointModule (k:=k) q.dst
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordStart q n)
  letI : Module (I → k) (OriginalWordJunction q n → k) :=
    endpointModule (k:=k) (matchingEndpointLabel q.dst (originalWordStart q n))
  intro z p
  have h := congrArg
      (fun F : ((J → k) ⊗[I → k] (OriginalLengthWord q n → k)) →ₗ[I → k]
        (OriginalWordJunction q n → k) => F z p)
      (matchingEndpointTensorRead_outerLeft (k:=k) q.dst (originalWordStart q n) q.src s)
  simpa only [LinearMap.comp_apply, endpointOuterScale_apply, originalPrependAtJunction_start] using h

theorem originalJunctionRead_finish_action (n : ℕ) (s : I → k) :
    letI := endpointModule (k:=k) q.dst
    letI := endpointModule (k:=k) (originalWordStart q n)
    ∀ (z : (J → k) ⊗[I → k] (OriginalLengthWord q n → k)) (p : OriginalWordJunction q n),
      matchingEndpointTensorRead (k:=k) q.dst (originalWordStart q n)
        (matchingTensorOuterRight q.dst (originalWordStart q n) (originalWordFinish q n) s z) p =
      s (finish q (originalPrependAtJunction q n p).val.start (originalPrependAtJunction q n p).val.arrows) *
        matchingEndpointTensorRead (k:=k) q.dst (originalWordStart q n) z p := by
  letI : Module (I → k) (J → k) := endpointModule (k:=k) q.dst
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordStart q n)
  letI : Module (I → k) (OriginalWordJunction q n → k) :=
    endpointModule (k:=k) (matchingEndpointLabel q.dst (originalWordStart q n))
  intro z p
  have h := congrArg
      (fun F : ((J → k) ⊗[I → k] (OriginalLengthWord q n → k)) →ₗ[I → k]
        (OriginalWordJunction q n → k) => F z p)
      (matchingEndpointTensorRead_outerRight (k:=k) q.dst (originalWordStart q n) (originalWordFinish q n) s)
  simpa only [LinearMap.comp_apply, endpointOuterScale_apply, originalPrependAtJunction_finish] using h

#print axioms originalPrependAtJunction_finish
#print axioms originalJunctionRead_source_action
#print axioms originalJunctionRead_finish_action
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
