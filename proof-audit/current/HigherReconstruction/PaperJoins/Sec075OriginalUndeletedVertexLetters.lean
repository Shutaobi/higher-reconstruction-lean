import HigherReconstruction.GXLocal

noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalOneVertex

open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.Moser
open Ordinary Jacobi
open scoped Classical

universe u
variable {k I J A : Type u} [Field k] [Fintype J] [Ring A] [Algebra k A] [IsLocalRing A]
    {q : GradedQuiver I J} {W : Series k J}

def vtx (G : Gamma q W) (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A) : I :=
  Classical.choose (Gamma.one_vertex (A := A) G φ)

theorem vtx_eq (G : Gamma q W) (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A)
    (i : I) : i = vtx G φ :=
  Gamma.single G φ i (vtx G φ)

def letters (G : Gamma q W) (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A) :
    Letter I J ≃ Letter PUnit.{u+1} J where
  toFun
    | .inl a => .inl a
    | .inr _ => .inr PUnit.unit
  invFun
    | .inl a => .inl a
    | .inr _ => .inr (vtx G φ)
  left_inv
    | .inl _ => rfl
    | .inr i => congrArg (fun j : I => (Sum.inr j : Letter I J)) (vtx_eq G φ i).symm
  right_inv
    | .inl _ => rfl
    | .inr ⟨⟩ => rfl

#print axioms vtx
#print axioms vtx_eq
#print axioms letters
end HigherReconstruction.PCDual.GZ.OriginalOneVertex
end