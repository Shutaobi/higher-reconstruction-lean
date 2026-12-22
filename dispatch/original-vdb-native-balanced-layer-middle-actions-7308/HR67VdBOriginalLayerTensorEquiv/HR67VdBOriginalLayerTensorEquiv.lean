import HigherReconstruction.HR67GZOriginalJunctionEquiv
import HigherReconstruction.HR67GZVertexBalancedSurjective
import HigherReconstruction.HR67GZVertexBalancedRebuild

/-! The actual length n+1 step: the balanced tensor of native first
letters with native length-n coefficients is linearly equivalent to
the original ordered length-(n+1) array. The two exterior actions
are retained; the middle vertex is not substituted for either one. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedQuotient CompletedGinzburg
open scoped Classical TensorProduct

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

def vdBOriginalLayerMiddleLabel (n : ℕ) (p : OriginalLengthWord q (n+1)) : I :=
  matchingEndpointLabel q.dst (originalWordStart q n) ((originalJunctionEquiv q n).symm p)

def vdBOriginalLayerMiddleReindex (n : ℕ) :
    letI := endpointModule (k:=k) (matchingEndpointLabel q.dst (originalWordStart q n))
    letI := endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
    (OriginalWordJunction q n → k) ≃ₗ[I → k] (OriginalLengthWord q (n+1) → k) := by
  letI : Module (I → k) (OriginalWordJunction q n → k) :=
    endpointModule (k:=k) (matchingEndpointLabel q.dst (originalWordStart q n))
  letI : Module (I → k) (OriginalLengthWord q (n+1) → k) :=
    endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
  exact
    { toEquiv := (originalJunctionCoeffEquiv (k:=k) q n).toEquiv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

section Finite
variable [Fintype I] [Fintype J]

private theorem vdBOriginalLayer_finite (n : ℕ) : Finite (OriginalLengthWord q n) := by
  letI : Finite (Literal.Short q n) := Literal.finite_short q n
  let f : OriginalLengthWord q n → Literal.Short q n := fun p => ⟨p.val, le_of_eq p.property⟩
  apply Finite.of_injective f
  intro p p' h
  exact Subtype.ext (congrArg (fun z : Literal.Short q n => z.val) h)

/-- Actual original first-letter tensor, not a new coefficient
comparison with a prescribed weak map. -/
def vdBOriginalLayerTensorEquiv (n : ℕ) :
    letI := endpointModule (k:=k) q.dst
    letI := endpointModule (k:=k) (originalWordStart q n)
    letI := endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
    ((J → k) ⊗[I → k] (OriginalLengthWord q n → k)) ≃ₗ[I → k]
      (OriginalLengthWord q (n+1) → k) := by
  letI : Module (I → k) (J → k) := endpointModule (k:=k) q.dst
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordStart q n)
  letI : Module (I → k) (OriginalWordJunction q n → k) :=
    endpointModule (k:=k) (matchingEndpointLabel q.dst (originalWordStart q n))
  letI : Module (I → k) (OriginalLengthWord q (n+1) → k) :=
    endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
  letI : Finite (OriginalLengthWord q n) := vdBOriginalLayer_finite q n
  letI : Fintype (OriginalLengthWord q n) := Fintype.ofFinite _
  let D := matchingEndpointTensorRead (k:=k) q.dst (originalWordStart q n)
  have hD : Function.Bijective D :=
    ⟨matchingEndpointTensorRead_injective q.dst (originalWordStart q n),
     matchingEndpointTensorRead_surjective q.dst (originalWordStart q n)⟩
  exact (LinearEquiv.ofBijective D hD).trans (vdBOriginalLayerMiddleReindex q n)

theorem vdBOriginalLayerTensorEquiv_read (n : ℕ) :
    letI := endpointModule (k:=k) q.dst
    letI := endpointModule (k:=k) (originalWordStart q n)
    letI := endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
    ∀ (z : (J → k) ⊗[I → k] (OriginalLengthWord q n → k))
      (p : OriginalWordJunction q n),
      (vdBOriginalLayerTensorEquiv (k:=k) q n).toLinearMap z (originalJunctionEquiv q n p) =
        matchingEndpointTensorRead (k:=k) q.dst (originalWordStart q n) z p := by
  letI : Module (I → k) (J → k) := endpointModule (k:=k) q.dst
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordStart q n)
  letI : Module (I → k) (OriginalLengthWord q (n+1) → k) :=
    endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
  intro z p
  change matchingEndpointTensorRead (k:=k) q.dst (originalWordStart q n) z
    ((originalJunctionEquiv q n).symm (originalJunctionEquiv q n p)) = _
  rw [Equiv.symm_apply_apply]

theorem vdBOriginalLayerTensorEquiv_tmul (n : ℕ) (x : J → k) (y : OriginalLengthWord q n → k) :
    letI := endpointModule (k:=k) q.dst
    letI := endpointModule (k:=k) (originalWordStart q n)
    letI := endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
    ∀ p : OriginalWordJunction q n,
      (vdBOriginalLayerTensorEquiv (k:=k) q n).toLinearMap (x ⊗ₜ[I → k] y) (originalJunctionEquiv q n p) =
        x p.val.1 * y p.val.2 := by
  letI : Module (I → k) (J → k) := endpointModule (k:=k) q.dst
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordStart q n)
  letI : Module (I → k) (OriginalLengthWord q (n+1) → k) :=
    endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
  intro p
  rw [vdBOriginalLayerTensorEquiv_read (k:=k) q n, matchingEndpointTensorRead_tmul]

theorem vdBOriginalLayerTensorEquiv_source (n : ℕ) (s : I → k) :
    letI := endpointModule (k:=k) q.dst
    letI := endpointModule (k:=k) (originalWordStart q n)
    letI := endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
    ∀ (z : (J → k) ⊗[I → k] (OriginalLengthWord q n → k))
      (p : OriginalWordJunction q n),
      (vdBOriginalLayerTensorEquiv (k:=k) q n).toLinearMap
          (matchingTensorOuterLeft q.dst (originalWordStart q n) q.src s z)
          (originalJunctionEquiv q n p) =
        s (originalWordStart q (n+1) (originalJunctionEquiv q n p)) *
          (vdBOriginalLayerTensorEquiv (k:=k) q n).toLinearMap z (originalJunctionEquiv q n p) := by
  letI : Module (I → k) (J → k) := endpointModule (k:=k) q.dst
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordStart q n)
  letI : Module (I → k) (OriginalLengthWord q (n+1) → k) :=
    endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
  intro z p
  rw [vdBOriginalLayerTensorEquiv_read (k:=k) q n, vdBOriginalLayerTensorEquiv_read (k:=k) q n]
  exact originalJunctionRead_source_action q n s z p

theorem vdBOriginalLayerTensorEquiv_finish (n : ℕ) (s : I → k) :
    letI := endpointModule (k:=k) q.dst
    letI := endpointModule (k:=k) (originalWordStart q n)
    letI := endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
    ∀ (z : (J → k) ⊗[I → k] (OriginalLengthWord q n → k))
      (p : OriginalWordJunction q n),
      (vdBOriginalLayerTensorEquiv (k:=k) q n).toLinearMap
          (matchingTensorOuterRight q.dst (originalWordStart q n) (originalWordFinish q n) s z)
          (originalJunctionEquiv q n p) =
        s (originalWordFinish q (n+1) (originalJunctionEquiv q n p)) *
          (vdBOriginalLayerTensorEquiv (k:=k) q n).toLinearMap z (originalJunctionEquiv q n p) := by
  letI : Module (I → k) (J → k) := endpointModule (k:=k) q.dst
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordStart q n)
  letI : Module (I → k) (OriginalLengthWord q (n+1) → k) :=
    endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
  intro z p
  rw [vdBOriginalLayerTensorEquiv_read (k:=k) q n, vdBOriginalLayerTensorEquiv_read (k:=k) q n]
  exact originalJunctionRead_finish_action q n s z p

end Finite

#print axioms vdBOriginalLayerTensorEquiv
#print axioms vdBOriginalLayerTensorEquiv_tmul
#print axioms vdBOriginalLayerTensorEquiv_source
#print axioms vdBOriginalLayerTensorEquiv_finish
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
