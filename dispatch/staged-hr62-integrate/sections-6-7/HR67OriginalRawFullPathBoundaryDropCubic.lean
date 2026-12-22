import HigherReconstruction.HR67OriginalRawFullPathCubicRadical
import HigherReconstruction.HR67OriginalRawChosenBoundaryValue

/-! Removing one actual cubic atom from a complete native boundary
does not change its evaluation modulo the same original End radical
cube. The full boundary and the cubic atom use the same Raw F. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg
open PCDual.GZ.OriginalTensorWords PCDual.GZ.AdicRadical
open scoped Classical

variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ maximalIdeal R)]
    {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
      (Raw.forget (E.differential.pc none)).data)
    {a : M ≃ₗ[R] ∀ _ : Unit, M}
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)

attribute [local instance] originalFullPathRingInst originalFullPathAlgebraInst

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "Aq" => (OriginalFullPathRing k (PCDual.GZ.gamma q))
local notation "Λ" => (Module.End R (R × M))

include D in
theorem originalRawFullPathEndHom_boundary_sub_cubic_mem_radical_cube
    (y : (PCDual.GZ.gamma q).Path → k) (hy : homogeneous (-1) y)
    (i : Option Unit) (u v w : Letter (Option Unit) J)
    (h : (PCDual.GZ.gamma q).Composable i [u, v, w]) :
    originalRawFullPathEndHom E F
      ((show Aq from E.d y) - (show Aq from Literal.atom (k:=k) (q:=Γq) i [u, v, w])) ∈
        (radical Λ)^3 := by
  let f : Aq →ₐ[k] Λ := originalRawFullPathEndHom E F
  let z : Aq := E.d y
  let m : Aq := Literal.atom (q:=Γq) i [u, v, w]
  have hz : f z = 0 := originalRawChosenPCBoundaryValue_zero E F y hy
  have hm : f m ∈ (radical Λ)^3 :=
    originalRawFullPathEndHom_atom_three_mem_radical_cube E F D i u v w h
  change f (z - m) ∈ (radical Λ)^3
  rw [map_sub, hz, zero_sub]
  exact Submodule.neg_mem _ hm

#print axioms originalRawFullPathEndHom_boundary_sub_cubic_mem_radical_cube
end HigherReconstruction.FiniteQuotient.Recognition
end
