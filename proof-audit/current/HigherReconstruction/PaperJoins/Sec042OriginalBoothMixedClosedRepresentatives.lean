import HigherReconstruction.HHPeriodDG

noncomputable section
namespace HigherReconstruction.Periodic.Cat

open HigherReconstruction.HHBarMap.DGSide HigherReconstruction.BarCoderivation
universe u v w
variable {k : Type u} [Field k] {O : Type v} {U : Type w}
  {D : Cat.{u} U} [Enriched k D]

theorem originalBoothMark_closedRepresentatives
    (L : DG k D) (f : O → U) (Q : O) (M : U) (e : D.Iso (f Q) M 0) :
    ∃ (p : L.chain.Cy (f Q) M 0) (j : L.chain.Cy M (f Q) 0),
      (L.cohom (f Q) M 0 (L.chain.cls (f Q) M 0 p)).val = e.hom ∧
      (L.cohom M (f Q) 0 (L.chain.cls M (f Q) 0 j)).val = e.inv ∧
      L.chain.cls (f Q) (f Q) 0 (L.chain.mul p j) =
        L.chain.cls (f Q) (f Q) 0 (L.chain.one (f Q)) ∧
      L.chain.cls M M 0 (L.chain.mul j p) = L.chain.cls M M 0 (L.chain.one M) := by
  have rep (X Y : U) (a : D.space k X Y 0) :
      ∃ z : L.chain.Cy X Y 0, (L.cohom X Y 0 (L.chain.cls X Y 0 z)).val = a.val := by
    obtain ⟨w, hw⟩ := (L.cohom X Y 0).surjective a
    obtain ⟨z, rfl⟩ := (At.boundaries (L.chain.raw.space k X Y) (L.chain.d X Y) 0).mkQ_surjective w
    exact ⟨z, congrArg Subtype.val hw⟩
  obtain ⟨p, hp⟩ := rep (f Q) M ⟨e.hom, e.grade⟩
  obtain ⟨j, hj⟩ := rep M (f Q) ⟨e.inv, e.cog⟩
  refine ⟨p, j, hp, hj, ?_, ?_⟩
  · apply (L.cohom (f Q) (f Q) 0).injective
    apply Subtype.ext
    calc
      _ = D.mul (L.cohom (f Q) M 0 (L.chain.cls (f Q) M 0 p)).val
            (L.cohom M (f Q) 0 (L.chain.cls M (f Q) 0 j)).val := L.mul p j
      _ = D.one (f Q) := by rw [hp, hj]; exact e.left
      _ = _ := (L.one (f Q)).symm
  · apply (L.cohom M M 0).injective
    apply Subtype.ext
    calc
      _ = D.mul (L.cohom M (f Q) 0 (L.chain.cls M (f Q) 0 j)).val
            (L.cohom (f Q) M 0 (L.chain.cls (f Q) M 0 p)).val := L.mul j p
      _ = D.one M := by rw [hj, hp]; exact e.right
      _ = _ := (L.one M).symm

#print axioms originalBoothMark_closedRepresentatives
end HigherReconstruction.Periodic.Cat
