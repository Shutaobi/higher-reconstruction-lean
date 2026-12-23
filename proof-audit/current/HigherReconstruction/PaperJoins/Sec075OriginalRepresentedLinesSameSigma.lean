import HigherReconstruction.GZLiteralNCCROrbit
import HigherReconstruction.D5GeoOrbitClass
import HigherReconstruction.ITOrbit

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open PCDual.GZ.Jacobi.Weights
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open HHPrimitive PeifferLinear PeifferBridge TwoTerm
open FiniteQuotient.Recognition
variable {k : Type} [Field k]
open ResidueDual Series FiniteQuotient
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite

open Modifying D5Contact.Formal.Geometry

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace RepresentedRecognition75
variable {Λ Γ A : Type} [Ring Λ] [Ring Γ] [Algebra k Λ] [Algebra k Γ]
    [Ring A] [Algebra k A]
    (W : HAdjoin.Data k Λ) (Z : HAdjoin.Data k Γ)
    [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0]
    (F : Pack k W.words.fragment.H0) (Q : Pack k Z.words.fragment.H0)
    (E : Pack k A) (p : Represents W F) (q : Represents Z Q)
    (α : W.words.fragment.H0 ≃ₐ[k] A) (β : Z.words.fragment.H0 ≃ₐ[k] A)
    (σ : A ≃ₐ[k] A)

/-- The two concrete assertions about this one σ. Keeping their expansion at
general W and Z avoids normalizing two large geometric endomorphism models. -/
def readAt (s u : (balanced W).Choice) (r v : (balanced Z).Choice) : Prop :=
  (F.chart.intrinsic Q.chart ((α.trans σ).trans β.symm)).change.transportEquiv '' p.line = q.line ∧
  E.chart.phiStar E.chart σ 3 ''
      (F.chart.phiStar E.chart α 3 '' F.chart.canonicalCyclic ((p.coefficient s).cycle u)) =
    Q.chart.phiStar E.chart β 3 '' Q.chart.canonicalCyclic ((q.coefficient r).cycle v)

private theorem ofWindow (hcut : windowOver W Z ((α.trans σ).trans β.symm))
    (s u : (balanced W).Choice) (r v : (balanced Z).Choice) :
    readAt W Z F Q E p q α β σ s u r v := by
  have h := (p.first q ((α.trans σ).trans β.symm)).mp hcut
  refine ⟨h,?_⟩
  apply (F.chart.marked_orbit Q.chart E.chart α β σ
    ((p.coefficient s).cycle u) ((q.coefficient r).cycle v)).mpr
  rw [p.change_sections p s u, q.change_sections q r v] at h
  exact h
end RepresentedRecognition75

variable {T U : Type} [CommRing T] [CommRing U]
  [Algebra k T] [Algebra k U] [IsLocalRing T] [IsLocalRing U]
  [IsNoetherianRing T] [IsNoetherianRing U]
  [IsAdicComplete (IsLocalRing.maximalIdeal T) T] [IsAdicComplete (IsLocalRing.maximalIdeal U) U]
  [IsDomain T] [IsDomain U]
  {G H : Type} [AddCommGroup G] [AddCommGroup H]
  [Module k G] [Module k H] [Module T G] [Module U H]
  [IsScalarTower k T G] [IsScalarTower k U H]
  [Module.Finite T G] [Module.Finite U H]

  [Nontrivial G] [Nontrivial H] [IsEmpty (Corner T G)] [IsEmpty (Corner U H)]
open Standard
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

attribute [local instance] neActual

open Modifying D5Contact.Formal.Geometry

variable (B : Locus T G) (D : Locus U H)
  (resT : Function.Surjective (algebraMap k (T ⧸ IsLocalRing.maximalIdeal T)))
  (resU : Function.Surjective (algebraMap k (U ⧸ IsLocalRing.maximalIdeal U)))
  (p : Represents ((C T G).data k) (Standard.target k B.generator resT))
  (q : Represents ((C U H).data k) (Standard.target k D.generator resU))

variable {A L : Type} [Ring A] [Algebra k A] [Fintype L] [CharZero k]
    (α : (C T G).A k ≃ₐ[k] A) (β : (C U H).A k ≃ₐ[k] A)
    (ρ : MinPres k L A) {w : L → ℕ} (hw : ∀ j, 0 < w j)
    (hom : Homogeneous w (Chain.kernel ρ)) (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (f : HasLiteralPresentation G resT) (g : HasLiteralPresentation H resU)

omit [IsDomain T] [IsDomain U] [Nontrivial G] [Nontrivial H]
  [IsEmpty (Corner T G)] [IsEmpty (Corner U H)] in
include hw hom ch nul f g in
/-- The original literal arrows supply the two models before the comparison is
applied; this statement has no duality, Pack or section arguments. -/
private theorem originalCutOfTwoLiteral75 :
    ∃ (z : DG.Zigzag (Source.dg ((C T G).data k)) (Source.dg ((C U H).data k)))
      (σ : A ≃ₐ[k] A),
      induced ((C T G).data k) ((C U H).data k) z = (α.trans σ).trans β.symm ∧
      fullOver ((C T G).data k) ((C U H).data k) ((α.trans σ).trans β.symm) ∧
      windowOver ((C T G).data k) ((C U H).data k) ((α.trans σ).trans β.symm) := by
  have m := model_from_literal_min (k:=k) (R:=T) (M:=G) ρ resT f α
  have n := model_from_literal_min (k:=k) (R:=U) (M:=H) ρ resU g β
  exact homogeneous_data ((C T G).data k) ((C U H).data k) α β ρ hw hom ch nul m n

include hw hom ch nul f g in
/-- A single actual derived-quotient zigzag and a single σ work independently
of all four section choices. Unfold RepresentedRecognition75.readAt for
the two literal lines and the ordinary normalized HH³ equality. -/
theorem originalRepresentedOrbitOfLiteralPresentations75 :
    let W := (C T G).data k
    let Z := (C U H).data k
    let F := Standard.target k B.generator resT
    let Q := Standard.target k D.generator resU
    let E := First.common W F α
    ∃ (z : DG.Zigzag (Source.dg W) (Source.dg Z)) (σ : A ≃ₐ[k] A),
      induced W Z z = (α.trans σ).trans β.symm ∧ fullOver W Z ((α.trans σ).trans β.symm) ∧
      ∀ (s u : (balanced W).Choice) (r v : (balanced Z).Choice),
        RepresentedRecognition75.readAt W Z F Q E p q α β σ s u r v := by
  let W := (C T G).data k
  let Z := (C U H).data k
  let F := Standard.target k B.generator resT
  let Q := Standard.target k D.generator resU
  let E := First.common W F α
  obtain ⟨z,σ,hz,hfull,hcut⟩ := originalCutOfTwoLiteral75 resT resU α β ρ hw hom ch nul f g
  refine ⟨z,σ,hz,hfull,?_⟩
  exact RepresentedRecognition75.ofWindow W Z F Q E p q α β σ hcut

#print axioms RepresentedRecognition75.readAt
#print axioms originalRepresentedOrbitOfLiteralPresentations75
end HigherReconstruction.PeifferBar.Adjoined
