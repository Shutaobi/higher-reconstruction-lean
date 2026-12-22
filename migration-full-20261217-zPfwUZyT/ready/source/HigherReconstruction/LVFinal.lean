import HigherReconstruction.LVImage
import HigherReconstruction.KYFormal
import HigherReconstruction.GXLocal

/-!
# §7.3: arbitrary minimal quivers, with the one-vertex hypothesis deduced
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Extension
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Ordinary Weights
open scoped Classical
universe u

variable {k A I J : Type u} [Field k] [Ring A] [Algebra k A] [IsLocalRing A]
  [Fintype J] {q : GradedQuiver I J} {W : Series k J}

theorem direct_model (G : Gamma q W) (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A) :
    ∃ G' : Gamma (bouquet J) W, Nonempty (DG.Arrow G.dg G'.dg) := by
  obtain ⟨i,_,hi⟩ := G.one_vertex φ
  letI : Unique I := { default := i, uniq := fun j => hi j trivial }
  exact ⟨Vertex.image q G,⟨Vertex.reindex q G⟩⟩

theorem of_local (G : Gamma q W) (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A) : Model G.dg := by
  obtain ⟨G',⟨a⟩⟩ := direct_model G φ
  exact ⟨J,inferInstance,W,G',⟨.fwd (.nil _) a⟩⟩

theorem arbitrary_quiver
    {k A I J M N L : Type} [Field k] [CharZero k] [Ring A] [Algebra k A] [IsLocalRing A]
    [Fintype J] [Fintype N] [Fintype L]
    {q : GradedQuiver I J} {r : GradedQuiver M N}
    {W : Series k J} {V : Series k N}
    (ρ : MinPres k L A) {w : L → ℕ} (hw : ∀ a, 0 < w a)
    (h : Homogeneous w (Chain.kernel ρ))
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (G : Gamma q W) (H : Gamma r V)
    (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A)
    (ψ : (Coh.algebra H.dg).carrier.T ≃ₐ[k] A) :
    ∃ (z : DG.Zigzag G.dg H.dg) (σ : A ≃ₐ[k] A),
       ∀ x, σ (φ x) = ψ (Coh.along z x) :=
  identifies_algebraic ρ hw h ch nul (of_local G φ) (of_local H ψ) φ ψ

#print axioms direct_model
#print axioms of_local
#print axioms arbitrary_quiver
end HigherReconstruction.PCDual.GZ.Jacobi.Extension
