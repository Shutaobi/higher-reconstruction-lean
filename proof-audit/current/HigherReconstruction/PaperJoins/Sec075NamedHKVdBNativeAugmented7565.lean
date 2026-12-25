import HigherReconstruction.PaperJoins.Sec075OriginalAugmentedVdBToLiteralPresentation
import HigherReconstruction.PaperJoins.Sec075OriginalAugmentedVdBRawToAllVertexCoefficients
import HigherReconstruction.PaperJoins.Sec078OriginalPointedRawVdBSuppliesProvides
import HigherReconstruction.JNOrder

/-! A *relative* interface for HK (published Thm 3.12), IW (Lemma 2.23),
and VdB (Cor 9.3; Thm 11.2.1(1)⇒(2); Lemma 11.3.1; §10.3 and §6).
No new axiom. The external claim is the actual normalized source of the
ordinary augmented End, before deleting the free projector. Both consumers
below are internal. Record the native specialization in the literature
ledger; this file only defines its type and uses it if explicitly supplied.
The chosen tensor source and continuous augmentation are ONE weak arrow,
not two independently chosen ordinary H⁰ presentations. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open IsLocalRing ResidueDual.Series Standard
open PCDual PCDual.Unbounded PCDual.Ordinary PCDual.Joint
open PCDual.GZ PCDual.GZ.Literal
open PCDual.GZ.Literal.OriginalRawRead75
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical BigOperators

variable {k R M V : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  [Module.Finite R M] [IsNoetherianRing R] [IsLocalRing R]
  [IsAdicComplete (maximalIdeal R) R] [Fintype V]
  {N : V → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  {a : M ≃ₗ[R] ∀ i, N i}
  (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
  (D : EndAugmented (k:=k) a)

/-- The domain of an explicitly typed implication. We use only this domain
below, never its consequent: namely the actual scalar-idempotent equation
for the one and same raw augmented arrow in originalAugmentedRawCoefficients75. -/
abbrev OriginalAugmentationLawDomain7565 {P Q : Prop} (_consumer : P → Q) : Prop := P

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
structure NativeAugmentedHKVdBModel7565 where
  J : Type
  [finiteJ : Fintype J]
  q : GradedQuiver (Option V) J
  W : Moser.Series k J
  E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q)
  normal : Normal q W
  hrev : ∀ j p, E.d (PCDual.GZ.Literal.single (q:=q) (q.dst j) [reverse j]) p =
    gradient q W j p
  htime : ∀ i p, E.d (PCDual.GZ.Literal.single (q:=q) i [time i]) p =
    bracket q k Finset.univ i p
  raw : letI := residueFinite res
    (Raw.forget (Canonical.start R ((C R M).data k))).data.Hom
      (Raw.forget (E.differential.pc none)).data
  /-- The raw map is over the entire original vertex algebra: for all b it
  sends the weighted sum of vertices to the canonical image of D.i b.
  Using the domain of the already elaborated raw-to-coefficient lemma
  pins its source (I,J,q) without asking the elaborator to recover J
  through the underlying Raw.forget vector-space coercion. -/
  overBase : letI := residueFinite res
    OriginalAugmentationLawDomain7565
      (originalAugmentedRawCoefficients75 (R:=R) (q:=q)
        ((C R M).data k) (none : Option V) E D.i raw)

/- The exact original four-variable hypersurface/NCCR predicate is already
available, with normality, MCM End and third-projective ordinary syzygies.
The compound literature input uses the regular-hypersurface Gorenstein
fact and IW Prop 2.20 (dimension 3-sCY), Lemma 2.23 (all-prime NCCR).
The finite P=R×M is a direct R-module summand of the MCM End(P) via
its free R summand, hence MCM and reflexive on the normal base; its
finite ordinary projective bound gives finite global dimension.
The existing literal RootCondition says every nonconstant polynomial has a root;
this is exactly algebraic closedness and avoids importing an unused field layer.
The algebraically closed characteristic-zero field hypotheses match
HK author-version Thm 3.16/Cor 3.19 and the split quiver case in VdB §10.3.
The sign convention is W = -w in the degree-zero quiver (VdB (10.9));
the degree -2 time loop remains unchanged. -/
def NamedHKVdBNative7565
    {I : Type} [Fintype I] [IsDomain R]
    (F : HigherReconstruction.ResidueDual.Node.Chart.Equation k I R) : Prop :=
  ∀ (_ : HHPrimitive.Block.RootCondition k)
    (_ : HigherReconstruction.PeifferBar.Adjoined.Modifying.NCCRData F M),
    Nonempty (NativeAugmentedHKVdBModel7565 res D)

omit [CharZero k] in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem NativeAugmentedHKVdBModel7565.markedAtOriginalD
    (F : NativeAugmentedHKVdBModel7565 res D) : HasMarkedModel a res D := by
  letI := residueFinite res
  letI := F.finiteJ
  let X := (C R M).data k
  let v : Option V → Module.End R (R × M) := fun i => D.i (Pi.single i 1)
  obtain ⟨U, marks, weak⟩ := originalAugmentedRawCoefficients75
    (R:=R) (q:=F.q) X (none : Option V) F.E D.i F.raw F.overBase
  have hmarks : ∀ i, U.f ((chart (k:=k) (q:=PCDual.GZ.gamma F.q)).values
      (vertex (k:=k) (q:=PCDual.GZ.gamma F.q) i)) =
      (Canonical.presentation R X).E (v i) := by
    intro i
    dsimp only [v]
    first
    | exact marks i
    | simpa only [] using marks i
    | convert marks i using 1
      first
      | rfl
      | congr 1
        apply congrArg (fun x : Option V → k => D.i x)
        funext j
        by_cases h : j = i <;> simp [Pi.single_apply, h]
  obtain ⟨A, _, weakA⟩ := OriginalMarkedRead.restrictOriginalVdB75
    (R:=R) (q:=F.q) X (none : Option V) F.E v D.free D.total U hmarks weak
  exact ⟨F.J, F.finiteJ, F.q, F.W, F.E, F.normal, F.hrev, F.htime, A, weakA⟩

omit [CharZero k] in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem NativeAugmentedHKVdBModel7565.literal
    (F : NativeAugmentedHKVdBModel7565 res D) : HasLiteralPresentation M res :=
  HasMarkedModel.literal a res (NativeAugmentedHKVdBModel7565.markedAtOriginalD res D F)

#print axioms NativeAugmentedHKVdBModel7565.markedAtOriginalD

omit [CharZero k] in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem literalFromOriginalNCCRAndNamedHKVdB7565
    {I : Type} [Fintype I] [IsDomain R]
    (F : HigherReconstruction.ResidueDual.Node.Chart.Equation k I R)
    (roots : HHPrimitive.Block.RootCondition k)
    (h : HigherReconstruction.PeifferBar.Adjoined.Modifying.NCCRData F M)
    (hk : NamedHKVdBNative7565 res D F) :
    HasLiteralPresentation M res := by
  obtain ⟨model⟩ := hk roots h
  exact NativeAugmentedHKVdBModel7565.literal res D model

#print axioms literalFromOriginalNCCRAndNamedHKVdB7565

#print axioms NamedHKVdBNative7565
#print axioms NativeAugmentedHKVdBModel7565.literal
end HigherReconstruction.FiniteQuotient.Recognition

end
