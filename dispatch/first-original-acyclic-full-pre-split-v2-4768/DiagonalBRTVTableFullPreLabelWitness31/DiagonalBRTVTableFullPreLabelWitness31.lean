import HigherReconstruction.DiagonalBRTVAdmitHull

/-! A full restriction remains pretriangulated when its labels carry
the original shift and represented cone witnesses. The proof runs
before the concrete projective chart and uses only Hom restriction. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S} {p : S → Prop}

theorem fullPretriangulated_of_labelWitness31
    (hs : ∀ (x : Subtype p) n, ∃ y : Subtype p, L.Shift y.val x.val n)
    (hc : ∀ (x y : Subtype p) (f : L.ZMap x.val y.val 0), ∃ (z : Subtype p) (c : L.Test x.val y.val z.val),
      c.f = f ∧ c.represents) :
    (L.full (fun x : Subtype p => x.val)).Pretriangulated := by
  constructor
  · intro x n
    obtain ⟨y,a,b,ha,hb⟩ := hs x n
    exact ⟨y,a,b,ha,hb⟩
  · intro x y f
    obtain ⟨z,c,hf,hc⟩ := hc x y f
    exact ⟨z,⟨c.f,c.i,c.h,c.dh⟩,hf,fun W => hc W.val⟩

#print axioms fullPretriangulated_of_labelWitness31
end HigherReconstruction.PointRecovery.Morita.Table
end
