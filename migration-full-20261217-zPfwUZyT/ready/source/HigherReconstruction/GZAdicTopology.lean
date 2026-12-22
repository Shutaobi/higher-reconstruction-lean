import HigherReconstruction.GZAdicVertices
import HigherReconstruction.PCFiniteJets

noncomputable section
namespace HigherReconstruction.PCDual.GZ.AdicRadical
open CompletedBarFiniteAdic CompletedBarAdicTower
universe u
variable (k R A : Type u) [Field k] [CommRing R] [Algebra k R]
    [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R A]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]

def radBasis : PCTensor.Basis R A where
  atLevel n := ((radical A)^n).restrictScalars R
  anti := fun _ _ h _ hx => Ideal.pow_le_pow_right h hx

include k in
theorem same_topology :
    (PCTensor.adicBasis (IsLocalRing.maximalIdeal R) A).topology =
      (radBasis R A).topology := by
  let I := IsLocalRing.maximalIdeal R
  letI : IsAdicComplete I A := finite_complete I A (IsLocalRing.maximalIdeal_le_jacobson _)
  obtain ⟨N,hN⟩ := actual_cofinal k R A I (artin k)
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro h x hx
    obtain ⟨r,hr⟩ := h x hx
    exact ⟨N*r,fun y hy => hr _ ((hN r).1 hy)⟩
  · intro h x hx
    obtain ⟨r,hr⟩ := h x hx
    exact ⟨r,fun y hy => hr _ ((hN r).2 hy)⟩

#print axioms same_topology
end HigherReconstruction.PCDual.GZ.AdicRadical

