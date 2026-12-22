import HigherReconstruction.HR67OriginalMarkedCanonicalFirstLengthEmpty
import HigherReconstruction.HR67GZNativeShortArrowEquiv

/-! Restrict the already chosen pre-deletion first quotient along its
actual augmentation square. On the original radical layer, each
coordinate is exactly the original forward short word. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg
open scoped Classical

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

namespace OriginalSingleCurveHZeroInput
variable {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D)

def canonicalChosenRaw_arrowLayerShortEquiv :
    ↥D.originalArrowLayer ≃ₗ[k] ↥(LinearMap.ker (originalNativeShortEmptyRead (k:=k) P.q)) := by
  letI := residueFinite res
  letI := P.fin
  let E : OriginalEndRadicalSquareJet R M ≃ₗ[k]
      JetQuotient.Jet (pathLength (q:=PCDual.GZ.gamma P.q)) k 1 :=
    (originalRawChosenFirstLengthQuotientEquiv D P.E P.W P.normal
      P.reverse_rule P.time_rule (canonicalChosenRaw a res P)).toLinearEquiv
  have h (x : OriginalEndRadicalSquareJet R M) :
      x ∈ D.originalArrowLayer ↔ E x ∈ LinearMap.ker (originalNativeShortEmptyRead (k:=k) P.q) := by
    constructor
    · intro hx
      apply LinearMap.mem_ker.mpr
      funext i
      exact (canonicalChosenRaw_firstLengthArrowKernel a res P x).mp hx i
    · intro hx
      apply (canonicalChosenRaw_firstLengthArrowKernel a res P x).mpr
      intro i
      exact congrFun (LinearMap.mem_ker.mp hx) i
  exact
    { toFun := fun x => ⟨E x.val, (h _).mp x.property⟩
      invFun := fun y => ⟨E.symm y.val, (h _).mpr (by
        rw [E.apply_symm_apply]
        exact y.property)⟩
      left_inv := fun x => Subtype.ext (E.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (E.apply_symm_apply y.val)
      map_add' := fun x y => Subtype.ext (map_add E x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul E c x.val) }

def canonicalChosenRaw_arrowLayerCoords : ↥D.originalArrowLayer ≃ₗ[k] (P.J → k) := by
  letI := P.fin
  exact (canonicalChosenRaw_arrowLayerShortEquiv a res P).trans (originalNativeShortArrowEquiv P.q)

theorem canonicalChosenRaw_arrowLayerCoords_read (z : ↥D.originalArrowLayer) (j : P.J) :
    letI := residueFinite res
    letI := P.fin
    canonicalChosenRaw_arrowLayerCoords a res P z j =
      (originalRawChosenFirstLengthQuotientEquiv D P.E P.W P.normal
        P.reverse_rule P.time_rule (canonicalChosenRaw a res P) z.val :
        JetQuotient.Jet (pathLength (q:=PCDual.GZ.gamma P.q)) k 1)
          (originalNativeShortForward P.q j) := rfl

theorem canonicalChosenRaw_arrowLayerCoords_inverse (f : P.J → k) :
    letI := residueFinite res
    letI := P.fin
    ((canonicalChosenRaw_arrowLayerCoords a res P).symm f).val =
      (originalRawChosenFirstLengthQuotientEquiv D P.E P.W P.normal
        P.reverse_rule P.time_rule (canonicalChosenRaw a res P)).symm
          (originalNativeShortArrowFill P.q f) := rfl

#print axioms canonicalChosenRaw_arrowLayerShortEquiv
#print axioms canonicalChosenRaw_arrowLayerCoords_read
#print axioms canonicalChosenRaw_arrowLayerCoords_inverse
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
