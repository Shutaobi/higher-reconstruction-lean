import HigherReconstruction.PeifferJetEntries

/-! # Noetherian Zariski contact group charts
Continuity refers to each translation and inversion separately.
No use of the (incorrect in general) product-topology joint continuity. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

namespace Frame
variable {ι : Type} [Fintype ι] (b : Module.Basis ι k A)
open Moser.AffineZariski TopologicalSpace


def topology : TopologicalSpace (group k A) :=
  TopologicalSpace.induced (code b) (affineTopology _ k)

theorem noetherian : @NoetherianSpace (group k A) (topology b) := by
  letI : TopologicalSpace (Coord ι → k) := affineTopology _ k
  letI : TopologicalSpace (group k A) := topology b
  letI : NoetherianSpace (Coord ι → k) := finite_affine_noetherian
  exact (show Topology.IsInducing (code b) from ⟨rfl⟩).noetherianSpace

omit [Fintype ι] in
theorem regular (f : group k A → group k A)
    (h : ∀ i, Expression (code b) (fun g => code b (f g) i)) :
    @Continuous _ _ (topology b) (topology b) f := by
  letI : TopologicalSpace (Coord ι → k) := affineTopology _ k
  letI : TopologicalSpace (group k A) := topology b
  have e : Topology.IsInducing (code b) := ⟨rfl⟩
  apply continuous_iff_isClosed.mpr
  intro S hs
  obtain ⟨C,hC,he⟩ := e.isClosed_iff.mp hs
  obtain ⟨P,rfl⟩ := closed_iff.mp hC
  obtain ⟨Q,hQ⟩ := polynomial_preimage (code b) (fun a => code b (f a)) h P
  rw [← he]
  exact e.isClosed_iff.mpr ⟨zeroSet Q,closed_iff.mpr ⟨Q,rfl⟩,hQ.symm⟩

theorem left (a : group k A) :
    @Continuous _ _ (topology b) (topology b) (fun g => a*g) :=
  regular b _ (translate_left b a)

theorem right (a : group k A) :
    @Continuous _ _ (topology b) (topology b) (fun g => g*a) :=
  regular b _ (translate_right b a)

omit [Fintype ι] in
theorem inverse :
    @Continuous _ _ (topology b) (topology b) (fun g => g⁻¹) :=
  regular b _ (inverse_entry b)

#print axioms noetherian
#print axioms regular
end Frame
end HigherReconstruction.ContactDescent

