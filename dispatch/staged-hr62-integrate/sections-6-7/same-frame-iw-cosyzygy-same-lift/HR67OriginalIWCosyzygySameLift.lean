import HigherReconstruction.HR67OriginalIWCosyzygyMFLift
import HigherReconstruction.GUEven

/-! Keep an arbitrary original lift (g,r) on the given free cover
of M. Adjust the complementary middle map by the actual factored
difference r - r₀, so it has literally the same endpoint r
on ΩM, not merely a stably equal endpoint. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u

variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M] [Algebra K S]
  {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
  (U : Frame F M)

theorem nativeIWCosyzygy_sameLift (a : Module.End R M)
    (g : Module.End R (Fin n → R)) (r : Module.End R U.syz)
    (proj : U.cover.p.comp g = a.comp U.cover.p)
    (inc : g.comp U.cover.i = U.cover.i.comp r) :
    ∃ b : Module.End R (Fin m → R),
      b.comp U.dual.right.i = U.dual.right.i.comp a ∧
      U.dual.right.p.comp b = r.comp U.dual.right.p := by
  obtain ⟨z, rfl⟩ := U.full K a
  obtain ⟨g₀, proj₀, inc₀⟩ := U.syz_lift z
  obtain ⟨b, e, f⟩ := nativeIWCosyzygy_mfLift U z
  obtain ⟨t, ht⟩ := U.syz_unique (proj.trans proj₀.symm) inc inc₀
  obtain ⟨T, hT⟩ := Module.projective_lifting_property U.dual.right.p t U.dual.right.onto
  let c : Module.End R (Fin m → R) := T.comp (U.cover.i.comp U.dual.right.p)
  refine ⟨b + c, LinearMap.ext fun x => ?_, LinearMap.ext fun y => ?_⟩
  · change b (U.dual.right.i x) +
        T (U.cover.i (U.dual.right.p (U.dual.right.i x))) = U.dual.right.i (U.act z x)
    rw [U.dual.right.zero, map_zero, map_zero, add_zero]
    exact LinearMap.congr_fun e x
  · let x : U.syz := U.dual.right.p y
    change U.dual.right.p (b y + T (U.cover.i x)) = r x
    have h₁ : U.dual.right.p (b y) = U.opposite.act (rotate z) x :=
      LinearMap.congr_fun f y
    have h₂ : U.dual.right.p (T (U.cover.i x)) = r x - U.opposite.act (rotate z) x :=
      (LinearMap.congr_fun hT (U.cover.i x)).trans (LinearMap.congr_fun ht x)
    rw [map_add, h₁, h₂]
    abel

#print axioms nativeIWCosyzygy_sameLift
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
