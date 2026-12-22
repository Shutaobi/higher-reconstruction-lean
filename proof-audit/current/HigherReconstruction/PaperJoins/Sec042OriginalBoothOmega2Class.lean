import HigherReconstruction.HHPeriodIsoUnit

noncomputable section
namespace HigherReconstruction.Periodic.Cat

open HHPrimitive.COS HHBarMap.DGSide
universe u v
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]

/-- Read the negative-two class through the same comparison at the actual
singularity object. Its image is the specified stable periodicity morphism,
not an arbitrarily selected invertible class of the same degree. -/
theorem originalBoothOmega2_class42 {Q : AlgebraDG k} (L : DG k C) (V : O)
    (b : Booth Q (L.endDG V)) (period : C.Iso V V (-2)) :
    ∃! δ : H Q (-2), (L.cohom V V (-2) (b.xi.onH (-2) δ)).val = period.hom := by
  let w : C.space k V V (-2) := ⟨period.hom, period.grade⟩
  let e := L.cohom V V (-2)
  have h := e.bijective.comp (b.comparison (-2) (by decide))
  obtain ⟨δ, hd⟩ := h.surjective w
  refine ⟨δ, congrArg Subtype.val hd, ?_⟩
  intro δ' hδ'
  apply h.injective
  exact (show e (b.xi.onH (-2) δ') = w from Subtype.ext hδ').trans hd.symm

#print axioms originalBoothOmega2_class42
end HigherReconstruction.Periodic.Cat
