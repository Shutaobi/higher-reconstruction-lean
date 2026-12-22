import HigherReconstruction.GWFinal

/-!
# From degreewise completed Ginzburg isomorphism to actual ordinary arrows
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Extension
open Chain Weights Ordinary
variable {K L : Type u} [Fintype J] [Fintype K] [Fintype L]
  {W : Series k J} {V : Series k K}

/-- All data used on forgetting completion. The input need not specify its action on
the Jacobi algebra. Continuity in the original topology is not needed by this step. -/
structure Iso (G : Gamma (bouquet J) W) (H : Gamma (bouquet K) V) where
  E : PathArray k J ≃ₗ[k] PathArray k K
  graded : ∀ x i, E x ∈ H.gr.C i ↔ x ∈ G.gr.C i
  unit : E G.ambient.unit = H.ambient.unit
  product : ∀ x y, E (G.ambient.mul x y) = H.ambient.mul (E x) (E y)
  deriv : ∀ x, E (G.gr.d x) = H.gr.d (E x)

namespace Iso
variable {G : Gamma (bouquet J) W} {H : Gamma (bouquet K) V} (e : Iso G H)

def chain : HigherReconstruction.CompletedFiltration.Chain G.gr H.gr :=
  ⟨e.E.toLinearMap,fun h => (e.graded _ _).mpr h,e.deriv⟩

theorem quasi : QuasiIso e.chain := by
  apply ConeExact.quasiIso
  intro n x y _ hy _ h
  obtain ⟨y,rfl⟩ := e.E.surjective y
  exact ⟨y,0,(e.graded _ _).mp hy,(H.gr.C _).zero_mem,
    e.E.injective (h.symm.trans (e.deriv y).symm),by rw [map_zero,add_zero];rfl⟩

def arrow : DG.Arrow G.dg H.dg := G.ambient.ordinaryArrow H.ambient e.chain e.unit e.product e.quasi

end Iso

/-- Keller–Yang, Lemma 2.9, only the one-vertex case and only the consequences used
after forgetting completion. This is a named external input until independently proved. -/
def KellerYang (k : Type u) [Field k] : Prop :=
  ∀ {J K : Type u} [Fintype J] [Fintype K] {W : Series k J} {V : Series k K}
    (G : Gamma (bouquet J) W) (H : Gamma (bouquet K) V),
    Right (potential G.normal) (potential H.normal) → Nonempty (Iso G H)

#print axioms Iso.arrow
#print axioms KellerYang
end Extension
end HigherReconstruction.PCDual.GZ.Jacobi
