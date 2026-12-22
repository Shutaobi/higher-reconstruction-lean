import HigherReconstruction.D5GeoCompletedChartCorners
import Mathlib.RingTheory.TensorProduct.Basic

/-! Re-index the original endomorphism algebra in a genuine
V76 pointed specialization, while retaining the same scalar map,
same time-kernel and same ring below. The central tensor changes
by the inverse of the original certified algebra equivalence. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open Cech
open scoped TensorProduct
universe u
variable {R S U A W W' : Type u} [CommRing R] [CommRing S] [CommRing U]
    [Ring A] [Ring W] [Ring W'] [Algebra R A] [Algebra U S] [Algebra U W] [Algebra U W']
variable {f : Time.FibreMap R S} {ins : W →+* A}

def Pointed.reindexOriginal (p : Pointed U f ins) (F : W' ≃ₐ[U] W) :
    Pointed U f (ins.comp F.toRingEquiv.toRingHom) := by
  let E : (S ⊗[U] W) ≃ₐ[S] (S ⊗[U] W') :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) F.symm
  refine ⟨{ red := E.toRingEquiv.toRingHom.comp p.reduction.red
            scalars := ?_
            onto := E.surjective.comp p.reduction.onto
            kernel := ?_ }, ?_⟩
  · intro r
    change E (p.reduction.red (algebraMap R A r)) = _
    rw [p.reduction.scalars, E.commutes]
  · intro x
    change E (p.reduction.red x) = 0 ↔ _
    constructor
    · intro h
      have z : p.reduction.red x = 0 := E.injective (h.trans (map_zero E).symm)
      exact (p.reduction.kernel x).mp z
    · intro h
      exact (congrArg E ((p.reduction.kernel x).mpr h)).trans (map_zero E)
  · intro x
    change E (p.reduction.red (ins (F x))) = _
    rw [p.original]
    change Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) F.symm
      ((1 : S) ⊗ₜ[U] F x) = _
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    change (1 : S) ⊗ₜ[U] F.symm (F x) = (1 : S) ⊗ₜ[U] x
    rw [F.symm_apply_apply]

theorem Pointed.reindexOriginal_reduction (p : Pointed U f ins) (F : W' ≃ₐ[U] W) (x : A) :
    (p.reindexOriginal F).reduction.red x =
      Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) F.symm (p.reduction.red x) := rfl

#print axioms Pointed.reindexOriginal
#print axioms Pointed.reindexOriginal_reduction
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
