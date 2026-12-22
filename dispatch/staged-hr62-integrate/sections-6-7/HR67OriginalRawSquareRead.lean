import HigherReconstruction.HR67OriginalEndFirstArrowLayer
import HigherReconstruction.GZEndPCAugmentation
import HigherReconstruction.GZLiteralArrow

/-! Read the same original pre-deletion Raw comparison in the actual
marked End radical-square quotient. The source multiplication is its
own native convolution. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg PCDual.GZ.AdicRadical
open scoped Classical
universe u
variable {k R M J : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ maximalIdeal R)]
  {q : GradedQuiver (Option Unit) J} {E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q)}

local notation "Λ" => Module.End R (R × M)
local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "q₂" => Ideal.Quotient.mkₐ k ((radical Λ)^2)
local notation "X" => (C R M).data k
local notation "K" => (Canonical.presentation R X)
local notation "A" => (Canonical.start R X)
local notation "T" => Dual k (Test k (Option Unit) (Letter (Option Unit) J) (PCDual.GZ.gamma q))
variable (F : (Raw.forget A).data.Hom (Raw.forget (E.differential.pc none)).data)

def originalRawSquareRead : T →ₗ[k] Q :=
  q₂.toLinearMap.comp ((K).E.symm.toLinearMap.comp F.f.f)

theorem originalRawSquareRead_mul (x y : T) :
    originalRawSquareRead F (convolution x y) =
      originalRawSquareRead F x * originalRawSquareRead F y := by
  let u : Λ := (K).E.symm (F.f.f x)
  let v : Λ := (K).E.symm (F.f.f y)
  have hu : (K).E u = F.f.f x := (K).E.apply_symm_apply _
  have hv : (K).E v = F.f.f y := (K).E.apply_symm_apply _
  have h : F.f.f (convolution x y) = (A).data.pointed.mul (F.f.f x) (F.f.f y) := by
    have h' := F.mult x y
    change F.f.f ((E.differential.algebra none).pointed.mul x y) =
      (A).data.pointed.mul (F.f.f x) (F.f.f y) at h'
    exact h'
  have h' : (K).E.symm (F.f.f (convolution x y)) = u * v := by
    apply (K).E.injective
    calc
      (K).E ((K).E.symm (F.f.f (convolution x y))) = F.f.f (convolution x y) :=
        (K).E.apply_symm_apply _
      _ = (A).data.pointed.mul (F.f.f x) (F.f.f y) := h
      _ = (A).data.pointed.mul ((K).E u) ((K).E v) := congrArg₂ (A).data.pointed.mul hu.symm hv.symm
      _ = (K).E (u * v) := ((K).mul u v).symm
  change q₂ ((K).E.symm (F.f.f (convolution x y))) = q₂ u * q₂ v
  rw [h', map_mul]

variable {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)

theorem originalRawSquareRead_vertex
    (hmarks : ∀ i, F.f.f (vertex (k:=k) (q:=PCDual.GZ.gamma q) i) = D.pcSection (Pi.single i 1))
    (i : Option Unit) :
    originalRawSquareRead F (vertex (q:=PCDual.GZ.gamma q) i) =
      D.radicalSquareSection (Pi.single i 1) := by
  change q₂ ((K).E.symm (F.f.f (vertex (q:=PCDual.GZ.gamma q) i))) = q₂ (D.i (Pi.single i 1))
  rw [hmarks i]
  change q₂ ((K).E.symm ((K).E (D.i (Pi.single i 1)))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem originalRawSquareRead_radicalRead (x : T) :
    D.radicalSquareRead (originalRawSquareRead F x) = D.pcRead (F.f.f x) := rfl

#print axioms originalRawSquareRead_mul
#print axioms originalRawSquareRead_vertex
#print axioms originalRawSquareRead_radicalRead
end HigherReconstruction.FiniteQuotient.Recognition
end
