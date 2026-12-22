import HigherReconstruction.HR67GZVertexBalancedAction

/-! Transport an exterior module action along an additive equivalence
without changing its additive group. The displayed action read,
rather than equality of instance expressions, exposes the transport. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

universe u
variable {L T U : Type u} [Semiring L] [AddCommGroup T] [AddCommGroup U] [Module L U]
  (e : T ≃+ U)

def vdBOriginalPullScalar : Module L T := by
  letI : SMul L T := ⟨fun s x => e.symm (s • e x)⟩
  exact Function.Injective.module L e.toAddMonoidHom e.injective
    (fun s x => e.apply_symm_apply (s • e x))

theorem vdBOriginalPullScalar_read (s : L) (x : T) :
    letI := vdBOriginalPullScalar (L:=L) e
    e (s • x) = s • e x := by
  letI : Module L T := vdBOriginalPullScalar (L:=L) e
  change e (e.symm (s • e x)) = s • e x
  exact e.apply_symm_apply _

def vdBOriginalPullScalarLinearEquiv :
    letI := vdBOriginalPullScalar (L:=L) e
    T ≃ₗ[L] U := by
  letI : Module L T := vdBOriginalPullScalar (L:=L) e
  exact
    { toEquiv := e.toEquiv
      map_add' := map_add e
      map_smul' := vdBOriginalPullScalar_read (L:=L) e }

theorem vdBOriginalPullScalarLinearEquiv_read (x : T) :
    letI := vdBOriginalPullScalar (L:=L) e
    vdBOriginalPullScalarLinearEquiv (L:=L) e x = e x := rfl

#print axioms vdBOriginalPullScalar
#print axioms vdBOriginalPullScalar_read
#print axioms vdBOriginalPullScalarLinearEquiv_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
