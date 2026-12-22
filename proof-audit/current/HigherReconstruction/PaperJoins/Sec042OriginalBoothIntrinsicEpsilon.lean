import HigherReconstruction.HHPeriodRealized

noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG.Action

open HigherReconstruction.HHBarMap.DGSide HigherReconstruction.BarCoderivation
universe u v
variable {k : Type u} [Field k] {O U : Type v} {C : Cat.{u} O} {D : Cat.{u} U}
  [Enriched k C] [Enriched k D] {A : DG k C} {L : DG k D}
  {f : O → U} {F : Functor C D f} {Q : O}

/-- The image of the degree -1 Drinfeld generator for this very kernel object. -/
theorem originalBoothIntrinsic_contraction (x : Action A L F Q)
    (Y : O) (hY : C.Intrinsic Y) :
    ∃ c ∈ L.chain.raw.W (f Y) (f Y) (-1),
      L.chain.d (f Y) (f Y) c = L.chain.raw.one (f Y) := by
  have t := x.arrow.recovers x.generator x.booth x.period
  have hz : D.one (f Y) = 0 := (t.intrinsic_kernel Y).mp hY
  have hc : L.chain.cls (f Y) (f Y) 0 (L.chain.one (f Y)) = 0 := by
    apply (L.cohom (f Y) (f Y) 0).injective
    rw [map_zero]
    apply Subtype.ext
    exact (L.one (f Y)).trans hz
  change (At.boundaries (L.chain.raw.space k (f Y) (f Y))
    (L.chain.d (f Y) (f Y)) 0).mkQ (L.chain.one (f Y)) = 0 at hc
  rw [At.zero_iff] at hc
  exact hc

#print axioms originalBoothIntrinsic_contraction
end HigherReconstruction.Periodic.Cat.DG.Action
