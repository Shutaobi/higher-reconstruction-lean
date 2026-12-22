import HROriginalKMNativeSpecPushout
import HROriginalKMPrincipalRingScheme
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! For a split quotient to the base field, a point of an exact affine
chart over that origin lifts through the actual scheme pullback. Use the
domain quotient by the point's prime ideal, not an assumption that
underlying points are preserved by arbitrary fibre products. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HROriginalKMPrincipalRingScheme
universe u
variable {A E F : Type u} [CommRing A] [CommRing E] [Field F]
variable {X Y : Scheme.{u}} {π : X ⟶ Spec (CommRingCat.of A)}
variable {f : Y ⟶ X} {b : Y ⟶ Spec (CommRingCat.of F)}
variable {j : Spec (CommRingCat.of E) ⟶ X} {p : A →+* E}

theorem actualPullback_closedOriginPointLift (q : A →+* F) (s : F →+* A)
    (hs : Function.RightInverse s q) (hj : j ≫ π = exactSpecMap p)
    (hPB : IsPullback f b π (exactSpecMap q))
    (x : Spec (CommRingCat.of E)) (hx : (exactSpecMap p).base x ∈ Set.range (exactSpecMap q).base) :
    ∃ y : Y, f.base y = j.base x := by
  obtain ⟨a, ha⟩ := hx
  let P := x.asIdeal
  letI : P.IsPrime := x.isPrime
  let u : E →+* E ⧸ P := Ideal.Quotient.mk P
  have killed : ∀ z : A, q z = 0 → p z ∈ P := by
    intro z hz
    have hz' : q z ∈ a.asIdeal := hz.symm ▸ a.asIdeal.zero_mem
    have hm : z ∈ ((exactSpecMap q).base a).asIdeal := hz'
    rw [ha] at hm
    exact hm
  let k : F →+* E ⧸ P := (u.comp p).comp s
  have hk : u.comp p = k.comp q := by
    apply RingHom.ext
    intro z
    have hz : q (z - s (q z)) = 0 := by
      rw [map_sub, hs (q z), sub_self]
    have hz' : u (p (z - s (q z))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (killed _ hz)
    change u (p z) = u (p (s (q z)))
    exact sub_eq_zero.mp (by simpa only [map_sub] using hz')
  have h : (exactSpecMap u ≫ j) ≫ π = exactSpecMap k ≫ exactSpecMap q := by
    rw [Category.assoc, hj]
    simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hk]
  let l := hPB.lift (exactSpecMap u ≫ j) (exactSpecMap k) h
  let z : Spec (CommRingCat.of (E ⧸ P)) := ⟨⊥, Ideal.bot_prime⟩
  have zread : (exactSpecMap u).base z = x := by
    apply PrimeSpectrum.ext
    ext t
    change u t ∈ (⊥ : Ideal (E ⧸ P)) ↔ t ∈ P
    exact (Ideal.mem_bot).trans Ideal.Quotient.eq_zero_iff_mem
  have lread : l ≫ f = exactSpecMap u ≫ j := hPB.lift_fst _ _ _
  refine ⟨l.base z, ?_⟩
  rw [← Scheme.comp_base_apply, lread, Scheme.comp_base_apply, zread]

#print axioms actualPullback_closedOriginPointLift
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
