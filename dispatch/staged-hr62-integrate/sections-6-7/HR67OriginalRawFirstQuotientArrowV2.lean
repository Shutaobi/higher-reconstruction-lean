import HigherReconstruction.HR67OriginalRawChosenFirstLengthQuotientEquiv
import HigherReconstruction.HR67OriginalRawChosenZeroArrayAugment
import HigherReconstruction.HR67GZOriginalLengthOneVertex
import HigherReconstruction.HR67GZOriginalNativeShortSpan

/-! For one supplied augmented Raw F, evaluate a genuine native
forward atom through F itself. Its class in the original End radical
layer has precisely the corresponding forward coordinate in the
first path jet. This works before deleting either marked vertex. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg PCDual.GZ.AdicRadical
open scoped Classical

variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ maximalIdeal R)]
    {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
      (Raw.forget (E.differential.pc none)).data)

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "Λ" => (Module.End R (R × M))
local notation "q₂" => (Ideal.Quotient.mkₐ k ((radical Λ)^2))
local notation "Jet₁" => (JetQuotient.Jet (pathLength (q:=PCDual.GZ.gamma q)) k 1)

def originalRawChosenForwardEndValue (j : J) : Λ :=
    (Canonical.presentation R ((Standard.C R M).data k)).E.symm
      (F.f.f (nativeOriginalLengthOne (k:=k) q j))


theorem originalRawChosenForwardEndValue_read (j : J) :
    originalRawChosenForwardEndValue E F j = originalRawChosenZeroArrayValue E F
      (degreeProjection 0 (Literal.atom (q:=Γq) (q.src j) [PCDual.GZ.original j])) := by
  let L := (chart (k:=k) (q:=Γq)).values
  let w := Literal.atom (k:=k) (q:=Γq) (q.src j) [PCDual.GZ.original j]
  let x : ZeroArray k Γq := degreeProjection 0 w
  let g : Dual k (Test k (Option Unit) (Letter (Option Unit) J) Γq) → Λ :=
    fun u => (Canonical.presentation R ((Standard.C R M).data k)).E.symm (F.f.f u)
  have hw : homogeneous 0 w := atom_grade (q:=Γq) (q.src j) [PCDual.GZ.original j]
  have hrep : L.symm (extendLinear 0 x) = nativeOriginalLengthOne (k:=k) q j := by
    change L.symm (extendLinear 0 (degreeProjection 0 w)) = L.symm w
    exact congrArg L.symm (extend_project 0 hw)
  change g (nativeOriginalLengthOne (k:=k) q j) = originalRawChosenZeroArrayValue E F x
  calc
    _ = g (L.symm (extendLinear 0 x)) := congrArg g hrep.symm
    _ = _ := (originalRawChosenZeroArrayValue_read E F x).symm

variable {a : M ≃ₗ[R] ∀ _ : Unit, M}
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)

include D in
theorem originalRawChosenForwardEndValue_mem_radical (j : J) :
    originalRawChosenForwardEndValue E F j ∈ radical Λ := by
  rw [← D.kernel]
  change D.π (originalRawChosenForwardEndValue E F j) = 0
  rw [originalRawChosenForwardEndValue_read, originalRawChosenZeroArrayValue_augment_fromPCEmpty D E F]
  exact originalNativeZeroAugment_proj_zero
    (originalLengthFloor_atom (k:=k) (q:=Γq) (q.src j) [PCDual.GZ.original j])

def originalRawChosenForwardArrowLayer (j : J) : ↥D.originalArrowLayer :=
  ⟨q₂ (originalRawChosenForwardEndValue E F j),
    (D.originalArrowLayer_mk_iff _).mpr (originalRawChosenForwardEndValue_mem_radical E F D j)⟩

variable [Fintype J] (W : Moser.Series k J) (normal : Normal q W)
  (rev : ∀ j p, E.d (Literal.single (q:=q) (q.dst j) [PCDual.GZ.reverse j]) p = gradient q W j p)
  (timeRows : ∀ i p, E.d (Literal.single (q:=q) i [PCDual.GZ.time i]) p = bracket q k Finset.univ i p)

theorem originalRawChosenForwardArrowLayer_firstJet (j : J) :
    (originalRawChosenFirstLengthQuotientEquiv D E W normal rev timeRows F
      (originalRawChosenForwardArrowLayer E F D j).val : Jet₁) =
      (Pi.single (originalNativeShortForward q j) (1 : k) : Jet₁) := by
  let e := originalRawChosenFirstLengthQuotientEquiv D E W normal rev timeRows F
  let x : ZeroArray k Γq := degreeProjection 0
    (Literal.atom (q:=Γq) (q.src j) [PCDual.GZ.original j])
  change (e (q₂ (originalRawChosenForwardEndValue E F j)) : Jet₁) = _
  calc
    _ = (e (q₂ (originalRawChosenZeroArrayValue E F x)) : Jet₁) :=
      congrArg (fun y : Λ => (e (q₂ y) : Jet₁)) (originalRawChosenForwardEndValue_read E F j)
    _ = JetQuotient.cut (pathLength (q:=Γq)) 1 x :=
      (originalRawChosenFirstLengthQuotientEquiv_mk D E W normal rev timeRows F
        (originalRawChosenZeroArrayValue E F x)).trans
        (originalRawChosenFirstLengthCut_value E W normal rev timeRows F x)
    _ = _ := originalNativeShortForward_cut_atom q j

#print axioms originalRawChosenForwardEndValue_read
#print axioms originalRawChosenForwardEndValue_mem_radical
#print axioms originalRawChosenForwardArrowLayer_firstJet
end HigherReconstruction.FiniteQuotient.Recognition
end
