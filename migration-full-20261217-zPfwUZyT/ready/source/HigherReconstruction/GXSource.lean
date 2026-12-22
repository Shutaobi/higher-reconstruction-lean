import HigherReconstruction.GXLocal

/-!
# The local ordinary H⁰ hypothesis gives exactly one surviving vertex
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)
open Jacobi

open Ordinary Unbounded Joint
open HigherReconstruction.PCTensor
open HigherReconstruction.PCTensor.Words
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts

variable {R Λ : Type u} [CommRing R] [Algebra k R]
  [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]

variable (R) (X : HigherReconstruction.HAdjoin.Data k Λ)
  {q e} [Fintype J] {W : Series k J} {T : PC k}
  (hc : Function.Bijective (scalar R X))
  (p : Raw.Zigzag (Raw.forget (Canonical.start R X)) (Raw.forget T))
  (P : Presentation q e T W)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000


variable {B : Type u} [Ring B] [Algebra k B] [IsLocalRing B]
    (φ : (Coh.algebra (Source.dg X)).carrier.T ≃ₐ[k] B)

include hc p P φ in
theorem one_remains : ∃! i : I, i ≠ e := by
  let S := (actual q e).image P.normal P.target
  let z : DG.Zigzag (Source.dg X) S.dg := deletedBridge R X hc p P
  let ψ := (Coh.along z).symm.trans φ
  obtain ⟨i,_,hi⟩ := S.one_vertex ψ
  exact ⟨i.val,i.property,fun j hj => congrArg Subtype.val (hi ⟨j,hj⟩ trivial)⟩

include hc p P φ in
/-- No cardinality or choice of surviving vertex is a hypothesis. -/
theorem local_quotient :
    ∃ U : Series k {a : J // survives q e a},
      Normal (bouquet _) U ∧
      (∀ n w, U n w = W n (List.map Subtype.val w)) ∧
      Nonempty ((jacobi U).carrier.T ≃ₐ[k] B) := by
  obtain ⟨i,hi,hs⟩ := one_remains R X hc p P φ
  let L := single_vertex q e i hi hs (Equiv.refl _)
  let E := quotientJac R X hc p P i hi hs (Equiv.refl _)
  exact ⟨L.potential P.normal,L.normal P.normal,L.coeff P.normal,⟨E.symm.trans φ⟩⟩

#print axioms one_remains
#print axioms local_quotient
end HigherReconstruction.PCDual.GZ
