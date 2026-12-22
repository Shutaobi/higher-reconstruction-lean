import HigherReconstruction.HR67GZOriginalFullPathAugmentationIdeal
import HigherReconstruction.HR67OriginalRawChosenPCEmptyCoordinate

/-! Read the very same supplied pre-deletion Raw map on the entire
original word-coefficient product and on the actual End algebra.
No degree-zero quotient or reconstructed arrow is inserted. -/

noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg
open PCDual.GZ.OriginalTensorWords
open scoped Classical

variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ maximalIdeal R)]
    {q : GradedQuiver (Option Unit) J}
    (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))

attribute [local instance] originalFullPathRingInst originalFullPathAlgebraInst

local notation "Λ" => Module.End R (R × M)
local notation "Γq" => PCDual.GZ.gamma q
local notation "S" => Canonical.start R ((C R M).data k)
local notation "P" => Canonical.presentation R ((C R M).data k)
local notation "T₀" => Test k (Option Unit) (Letter (Option Unit) J) (PCDual.GZ.gamma q)

variable (F : (Raw.forget S).data.Hom (Raw.forget (E.differential.pc none)).data)

def originalRawFullPathEndLinear : ((PCDual.GZ.gamma q).Path → k) →ₗ[k] Λ :=
  (P).E.symm.toLinearMap.comp
    (F.f.f.comp (chart (k:=k) (q:=Γq)).values.symm.toLinearMap)

private theorem originalRawFullPathEndLinear_one :
    originalRawFullPathEndLinear E F (chart.values (unit (k:=k) (q:=Γq))) = 1 := by
  apply (P).E.injective
  change (P).E ((P).E.symm (F.f.f (chart.values.symm (chart.values
    (unit (k:=k) (q:=Γq)))))) = (P).E 1
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, (P).one]
  exact F.one

private theorem originalRawFullPathEndLinear_product (x y : (PCDual.GZ.gamma q).Path → k) :
    originalRawFullPathEndLinear E F (prod x y) =
      originalRawFullPathEndLinear E F x * originalRawFullPathEndLinear E F y := by
  let L := (chart (k:=k) (q:=Γq)).values
  let u : Dual k T₀ := L.symm x
  let v : Dual k T₀ := L.symm y
  have hxy : L.symm (prod x y) = convolution u v := by
    apply L.injective
    have h : L (convolution u v) = prod (L u) (L v) :=
      CoefficientDifferential.coeff_mul u v
    rw [L.apply_symm_apply, h]
    exact congrArg₂ prod (L.apply_symm_apply x).symm (L.apply_symm_apply y).symm
  have hm : F.f.f (convolution u v) =
      (S).data.pointed.mul (F.f.f u) (F.f.f v) := by
    have h := F.mult u v
    change F.f.f ((E.differential.algebra none).pointed.mul u v) =
      (S).data.pointed.mul (F.f.f u) (F.f.f v) at h
    have hs : (E.differential.algebra none).pointed.mul u v = convolution u v :=
      AlgebraData.mul_eq (E.differential.algebra none) u v
    exact (congrArg F.f.f hs).symm.trans h
  let f := originalRawFullPathEndLinear E F
  have hx : (P).E (f x) = F.f.f u := (P).E.apply_symm_apply _
  have hy : (P).E (f y) = F.f.f v := (P).E.apply_symm_apply _
  apply (P).E.injective
  change (P).E ((P).E.symm (F.f.f (L.symm (prod x y)))) = (P).E (f x * f y)
  calc
    _ = F.f.f (convolution u v) := by rw [hxy, LinearEquiv.apply_symm_apply]
    _ = (S).data.pointed.mul (F.f.f u) (F.f.f v) := hm
    _ = (S).data.pointed.mul ((P).E (f x)) ((P).E (f y)) :=
      congrArg₂ (S).data.pointed.mul hx.symm hy.symm
    _ = _ := ((P).mul (f x) (f y)).symm

def originalRawFullPathEndHom : OriginalFullPathRing k Γq →ₐ[k] Λ where
  toFun := originalRawFullPathEndLinear E F
  map_zero' := map_zero (originalRawFullPathEndLinear E F)
  map_add' := map_add (originalRawFullPathEndLinear E F)
  map_one' := originalRawFullPathEndLinear_one E F
  map_mul' := originalRawFullPathEndLinear_product E F
  commutes' := by
    intro c
    change originalRawFullPathEndLinear E F (c • chart.values (unit (k:=k) (q:=Γq))) =
      algebraMap k Λ c
    rw [map_smul, originalRawFullPathEndLinear_one, Algebra.algebraMap_eq_smul_one]

variable {a : M ≃ₗ[R] ∀ _ : Unit, M}
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)

theorem originalRawFullPathEndHom_augment (x : OriginalFullPathRing k Γq) :
    D.π (originalRawFullPathEndHom E F x) = originalFullPathAugment Γq x := by
  funext i
  let z : Dual k T₀ := chart.values.symm x
  have h := originalRawChosenPCRead_emptyCoordinate D E F z i
  change D.π ((P).E.symm (F.f.f z)) i =
    chart.values z (originalNativeEmptyPath Γq i) at h
  change D.π ((P).E.symm (F.f.f z)) i = originalFullPathAugmentRead Γq x i
  exact h.trans ((congrFun
    ((chart (k:=k) (q:=Γq)).values.apply_symm_apply x) (originalNativeEmptyPath Γq i)).trans
    (originalFullPathAugmentRead_eval Γq x i).symm)

#print axioms originalRawFullPathEndHom
#print axioms originalRawFullPathEndHom_augment
end HigherReconstruction.FiniteQuotient.Recognition
end
