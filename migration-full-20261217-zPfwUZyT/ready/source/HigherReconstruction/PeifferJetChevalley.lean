import HigherReconstruction.PeifferJetRational
import HigherReconstruction.PeifferJetSpace

/-! # Chevalley applied to the actual projected stabilizer
The closed model is the finite polynomial system with identical
source and target. The image map is polynomial in the paired
coordinates by quotient_entry. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

namespace Frame
variable {ι : Type} [Fintype ι] (b : Module.Basis ι k A)
open Moser.AffineZariski

open Set
variable {B : Type w} [CommRing B] [Algebra k B] {η : Type} [Fintype η]
    (c : Module.Basis η k B)

include b in
theorem projected_piece (ch : ChevalleyOpen k) (x : A)
    (π : A →ₐ[k] B) (s : Function.Surjective π)
    (f : group k A →* group k B) (h : ∀ g y, (f g).val (π y) = π (g.val y)) :
    let H : Set (group k B) := ((stabilizer k x).map f : Set (group k B))
    ∃ U : Set (group k B), @IsOpen _ (topology c) U ∧
      (U ∩ @closure _ (topology c) H).Nonempty ∧ U ∩ @closure _ (topology c) H ⊆ H := by
  let H := (stabilizer k x).map f
  choose q hq using quotient_entry b c π s f h
  let e : (Coord ι → k) → Coord η → k := fun z i => MvPolynomial.eval z (q i)
  have eval_eq : (fun g => e (code b g)) = (fun g => code c (f g)) := funext (fun a => funext (fun i => hq i a))
  have eq : e '' zeroSet (system b x x) = code c '' (H : Set (group k B)) := by
    rw [← closed b x x,Set.image_image,eval_eq]
    change (fun g => code c (f g)) '' ((stabilizer k x) : Set (group k A)) =
      code c '' (f '' ((stabilizer k x) : Set (group k A)))
    rw [Set.image_image]
  have ne : (e '' zeroSet (system b x x)).Nonempty :=
    eq.symm ▸ ⟨_,1,H.one_mem,rfl⟩
  obtain ⟨U,hU,hne,hsub⟩ := ch _ _ (system b x x) q ne
  letI : TopologicalSpace (Coord η → k) := affineTopology _ k
  letI : TopologicalSpace (group k B) := topology c
  have d : Topology.IsInducing (code c) := ⟨rfl⟩
  change (U ∩ closure (e '' zeroSet (system b x x))).Nonempty at hne
  change U ∩ closure (e '' zeroSet (system b x x)) ⊆ e '' zeroSet (system b x x) at hsub
  rw [eq] at hne hsub
  refine ⟨code c ⁻¹' U,hU.preimage d.continuous,?_,?_⟩
  · obtain ⟨y,hy⟩ := hne
    obtain ⟨g,hg,rfl⟩ := hsub hy
    exact ⟨g,hy.1,subset_closure hg⟩
  · intro g hg
    have hgc : code c g ∈ closure (code c '' (H : Set (group k B))) := by
      have hgc := hg.2
      exact (show g ∈ code c ⁻¹' closure (code c '' (H : Set (group k B))) by
        rw [← d.closure_eq_preimage_closure_image]; exact hgc)
    obtain ⟨a,ha,ea⟩ := hsub ⟨hg.1,hgc⟩
    exact (code_injective c ea) ▸ ha

#print axioms projected_piece
end Frame
end HigherReconstruction.ContactDescent

