import HigherReconstruction.SCFinal

/-!
# Two right equivalences to a listed reference give a common completed enhancement
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

open Ordinary
variable {L : Type} [Fintype J] [Fintype K] [Fintype L]

theorem cy_meet {u v t : Free k J} (h : CyEq u t) (g : CyEq v t) : CyEq u v := by
  have hw : ∀ a, 0 < order J a := fun _ => Nat.zero_lt_one
  have hu := (asFormal u).property
  have hv := (asFormal v).property
  have ht := (asFormal t).property
  exact (cyclic_iff_all hw hu hv).mp fun n =>
    ((cyclic_iff_all hw hu ht).mpr h n).trans ((cyclic_iff_all hw hv ht).mpr g n).symm

theorem right_meet {u : Free k J} {v : Free k K} {t : Free k L}
    (h : Right u t) (g : Right v t) : Right u v := by
  obtain ⟨F,_,_,hF⟩ := h
  obtain ⟨E,_,_,hE⟩ := g
  apply right_mk (F.trans E.symm)
  have he := map_cyclic E.symm (cy_meet hF hE)
  rw [AlgEquiv.symm_apply_apply] at he
  exact he

theorem common {u : Free k L} (h : Recognized u)
    {W : Series k J} {V : Series k K}
    (G : Gamma (bouquet J) W) (H : Gamma (bouquet K) V)
    (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] JacRing (bare u))
    (ψ : (Coh.algebra H.dg).carrier.T ≃ₐ[k] JacRing (bare u)) :
    Nonempty (Extension.Iso G H) := by
  have hG := (h.2 G.normal ((h0 G).symm.trans φ)).1
  have hH := (h.2 H.normal ((h0 H).symm.trans ψ)).1
  exact KY.kellerYang k G H (right_meet hG hH)

theorem zigzag {u : Free k L} (h : Recognized u)
    {S T : DG k} (p : Extension.Model S) (q : Extension.Model T)
    (φ : (Coh.algebra S).carrier.T ≃ₐ[k] JacRing (bare u))
    (ψ : (Coh.algebra T).carrier.T ≃ₐ[k] JacRing (bare u)) :
    Nonempty (DG.Zigzag S T) := by
  obtain ⟨J,finJ,W,G,⟨a⟩⟩ := p
  obtain ⟨K,finK,V,H,⟨b⟩⟩ := q
  letI := finJ
  letI := finK
  obtain ⟨e⟩ := common h G H ((Coh.along a).symm.trans φ) ((Coh.along b).symm.trans ψ)
  exact ⟨(DG.Zigzag.fwd a e.arrow).concat b.symm⟩

#print axioms right_meet
#print axioms common
#print axioms zigzag
end HigherReconstruction.PCDual.GZ.Jacobi.Single
