import HigherReconstruction.GZAdicInitial
noncomputable section
open scoped Classical
namespace HigherReconstruction.PCDual.GZ.AdicRadical
universe u
variable {k R A V : Type u} [Field k] [CommRing R] [Ring A] [Algebra k A] [Algebra R A] [Fintype V] (I : Ideal R)
variable [IsAdicComplete I A] (e : V → A)

/-- If split basic is given directly on Λ/J, use the marked product
identification there. The extra finite-jet hypothesis then disappears. -/
def SplitFirstJet.ofBasic (b : (A ⧸ radical A) ≃ₐ[k] (V → k))
    (h : ∀ i, b ((Ideal.Quotient.mk (radical A)) (e i)) = Pi.single i 1) :
    SplitFirstJet (k:=k) I e := by
  let a := b.toAlgHom.comp (Ideal.Quotient.mkₐ k (radical A))
  have z (x : A) : a x = 0 ↔ x ∈ radical A := by
    change b ((Ideal.Quotient.mk (radical A)) x) = 0 ↔ _
    rw [← map_zero b,b.injective.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  let q := actualReduction k R A I 1
  let p := Ideal.Quotient.liftₐ (jetIdeal I 1) a
    (fun x hx => (z x).mpr (jet_inclusion I hx))
  have zq (x : A) : p (q x) = a x := rfl
  have J := comap_radical q.toRingHom (actualReduction_surj k R A I 1) (by
    rw [actualReduction_ker]; exact jet_inclusion I)
  refine ⟨p,?_,fun i => (zq (e i)).trans (h i)⟩
  ext x
  obtain ⟨y,rfl⟩ := actualReduction_surj k R A I 1 x
  change p (q y) = 0 ↔ q y ∈ radical (actualJet R A I 1)
  rw [zq,z]
  exact (show y ∈ radical A ↔ y ∈ Ideal.comap q.toRingHom (radical (actualJet R A I 1)) by rw [J])

#print axioms SplitFirstJet.ofBasic
end HigherReconstruction.PCDual.GZ.AdicRadical

