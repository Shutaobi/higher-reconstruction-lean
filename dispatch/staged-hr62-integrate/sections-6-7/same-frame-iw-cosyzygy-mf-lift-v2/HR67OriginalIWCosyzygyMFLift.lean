import HigherReconstruction.D5GeoOddSyzygy

/-! Use the same two matrix blocks on the complementary exact slice
0 → M → R^m → ΩM → 0. The object on the right here is the literal
syzygy in the original cover, not another choice of suspension. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u

variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M] [Algebra K S]
  {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
  (U : Frame F M)

theorem nativeIWCosyzygy_mfLift (z : F.ZE K) :
    ∃ b : Module.End R (Fin m → R),
      b.comp U.dual.right.i = U.dual.right.i.comp (U.act z) ∧
      U.dual.right.p.comp b = (U.opposite.act (rotate z)).comp U.dual.right.p := by
  obtain ⟨b, hb⟩ := h.down ((h.reduced m).comp z.val.2)
  have block (v : Fin m → S) : b (h.reduced m v) = h.reduced m (z.val.2 v) := hb v
  refine ⟨b, LinearMap.ext fun x => ?_, LinearMap.ext fun y => ?_⟩
  · obtain ⟨v, rfl⟩ := U.e.onto x
    change b (U.dual.j (U.e.p v)) = U.dual.j (U.act z (U.e.p v))
    rw [U.dual.jp, block, U.act_on, U.dual.jp]
    have hc : F.d₀ (z.val.1 v) = z.val.2 (F.d₀ v) :=
      commute (F := F.turn) (rotate z) v
    exact (congrArg (h.reduced m) hc).symm
  · obtain ⟨v, rfl⟩ := h.surj m y
    change U.dual.a.rangeRestrict (b (h.reduced m v)) =
      U.opposite.act (rotate z) (U.opposite.e.p v)
    calc
      _ = U.dual.a.rangeRestrict (h.reduced m (z.val.2 v)) :=
        congrArg U.dual.a.rangeRestrict (block v)
      _ = _ := (U.opposite.act_on (rotate z) v).symm

#print axioms nativeIWCosyzygy_mfLift
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
