import HigherReconstruction.DiagonalBRTVBoundedQuotientPureOne

/-! Native regrade identities and exact signed contraction cancellation.
The output degree is p+r+1, so no cast or comparison is supplied as input. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open BoundedCoh
universe u
variable {R : Type u} [CommRing R] {A B C : BoundedCoh R}

theorem regrade_regrade_word {p q r : ℤ} (h : p = q) (j : q = r) (f : Homogeneous A B p) :
    regrade j (regrade h f) = regrade (h.trans j) f := by
  subst q
  subst r
  simp only [regrade_refl_word]

theorem compose_regrade_outer_word {p q r : ℤ} (h : q = r)
    (g : Homogeneous B C q) (f : Homogeneous A B p) :
    compose (regrade h g) f =
      regrade (congrArg (fun d : ℤ => p+d) h) (compose g f) := by
  subst r
  simp only [regrade_refl_word]

theorem compose_regrade_inner_word {p q r : ℤ} (h : p = r)
    (g : Homogeneous B C q) (f : Homogeneous A B p) :
    compose g (regrade h f) =
      regrade (congrArg (fun d : ℤ => d+q) h) (compose g f) := by
  subst r
  simp only [regrade_refl_word]

theorem regrade_add_word {p q : ℤ} (h : p = q) (f g : Homogeneous A B p) :
    regrade h (f+g) = regrade h f + regrade h g := by
  subst q
  simp only [regrade_refl_word]

private abbrev S (r : ℤ) : R := degreeSign R r

theorem native_merge_cancellation {p r : ℤ}
    (g : Homogeneous B C r) (f : Homogeneous A B p) :
    delta (p+r) (S (R:=R) r • compose g f) +
      (S (R:=R) (r+1) •
        regrade (show p+(r+1) = (p+r)+1 by omega) (compose (delta r g) f) +
      (S (R:=R) (r-1) * S (R:=R) r) •
        regrade (show (p+1)+r = (p+r)+1 by omega) (compose g (delta p f))) = 0 := by
  let u := regrade (show p+(r+1) = (p+r)+1 by omega) (compose (delta r g) f)
  let v := regrade (show (p+1)+r = (p+r)+1 by omega) (compose g (delta p f))
  change delta (p+r) (S (R:=R) r • compose g f) + (S (R:=R) (r+1) • u + (S (R:=R) (r-1) * S (R:=R) r) • v) = 0
  rw [delta_smul, delta_compose]
  change S (R:=R) r • (u + S (R:=R) r • v) + (S (R:=R) (r+1) • u + (S (R:=R) (r-1) * S (R:=R) r) • v) = 0
  rw [smul_add, smul_smul]
  have e : (S (R:=R) r • u + (S (R:=R) r * S (R:=R) r) • v) + (S (R:=R) (r+1) • u + (S (R:=R) (r-1) * S (R:=R) r) • v) =
      (S (R:=R) r • u + S (R:=R) (r+1) • u) + ((S (R:=R) r * S (R:=R) r) • v + (S (R:=R) (r-1) * S (R:=R) r) • v) := by abel
  rw [e, ← add_smul, ← add_smul]
  obtain ⟨h1, _, h3⟩ := merge_square_signs_word (R:=R) r
  simp only [h1, h3, zero_smul, add_zero]

#print axioms regrade_regrade_word
#print axioms compose_regrade_outer_word
#print axioms compose_regrade_inner_word
#print axioms regrade_add_word
#print axioms native_merge_cancellation

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
