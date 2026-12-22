import HigherReconstruction.D5GeoOddSyzygy

noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame

open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity

universe u

variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R]
  [Algebra S R] [Algebra K S] [AddCommGroup M] [Module S M] [Module R M]
  [IsScalarTower S R M] {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}

/-- On the other exact row of the same two-periodic presentation, the induced
map is the same actual endomorphism of the syzygy as in `syz_lift`. -/
theorem sameFrameCosyzygyLift (U : Frame F M) (z : F.ZE K) :
    ∃ g : Module.End R (Fin m → R),
      g.comp U.dual.right.i = U.dual.right.i.comp (U.act z) ∧
      U.dual.right.p.comp g = (U.opposite.act (rotate z)).comp U.dual.right.p := by
  obtain ⟨g, hg⟩ := h.down ((h.reduced m).comp z.val.2)
  have eg (v : Fin m → S) : g (h.reduced m v) = h.reduced m (z.val.2 v) := hg v
  have jm (w : Fin n → S) : U.dual.j (U.e.p w) = h.reduced m (F.d₀ w) :=
    U.dual.jp w
  have pm (v : Fin m → S) : U.dual.right.p (h.reduced m v) = U.opposite.e.p v :=
    rfl
  have cm (w : Fin n → S) : F.d₀ (z.val.1 w) = z.val.2 (F.d₀ w) :=
    commute (h := h) (F := F.turn) (rotate z) w
  refine ⟨g, LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_⟩
  · obtain ⟨w, rfl⟩ := U.e.onto v
    change g (U.dual.j (U.e.p w)) = U.dual.j (U.act z (U.e.p w))
    calc
      g (U.dual.j (U.e.p w)) = g (h.reduced m (F.d₀ w)) := congrArg g (jm w)
      _ = h.reduced m (z.val.2 (F.d₀ w)) := eg _
      _ = h.reduced m (F.d₀ (z.val.1 w)) := congrArg (h.reduced m) (cm w).symm
      _ = U.dual.j (U.e.p (z.val.1 w)) := (jm _).symm
      _ = U.dual.j (U.act z (U.e.p w)) := congrArg U.dual.j (U.act_on z w).symm
  · obtain ⟨w, rfl⟩ := h.surj m v
    change U.dual.right.p (g (h.reduced m w)) =
      U.opposite.act (rotate z) (U.dual.right.p (h.reduced m w))
    calc
      U.dual.right.p (g (h.reduced m w)) =
          U.dual.right.p (h.reduced m (z.val.2 w)) := congrArg U.dual.right.p (eg w)
      _ = U.opposite.e.p (z.val.2 w) := pm _
      _ = U.opposite.act (rotate z) (U.opposite.e.p w) :=
        (U.opposite.act_on (rotate z) w).symm
      _ = U.opposite.act (rotate z) (U.dual.right.p (h.reduced m w)) :=
        congrArg (U.opposite.act (rotate z)) (pm w).symm

#check syz_lift
#print axioms sameFrameCosyzygyLift

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
