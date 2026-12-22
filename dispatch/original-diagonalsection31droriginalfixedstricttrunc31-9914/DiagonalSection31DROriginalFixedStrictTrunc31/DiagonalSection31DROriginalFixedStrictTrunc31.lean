import HigherReconstruction.HRFormsFinitePair

/-! The same two strict arrows in the original fixed/odd/even roof
descend to its existing finite quotients. The quotient calculation keeps
the shifted scalar sign of the installed forms bracket. It does not
claim that any individual quotient map is a quasi-isomorphism. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.IntervalQuotient

open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {P : Palette k I} {M : ℤ} {l : Side} {R : Module.End k (Arrays P)}
variable (H : DRData P .fixed l M R)

def mapFixedPos31 (p : ℤ) : Pos P .fixed M p →ₗ[k] Pos P l M p :=
  (R.comp (Pos P .fixed M p).subtype).codRestrict (Pos P l M p)
    (fun x => (H.linear 1).preserves x.property)

def mapFixedTrunc31 (p : ℤ) (m : ℕ) : Trunc P .fixed M p m →ₗ[k] Trunc P l M p m :=
  (layer P .fixed M p m).mapQ (layer P l M p m) (mapFixedPos31 H p) (by
    intro x hx
    change R x.val ∈ tail P l M ((m : ℤ)+1) p
    exact (H.linear ((m : ℤ)+1)).preserves hx)

theorem mapFixedTrunc_cut31 (p : ℤ) (m : ℕ) (x : Pos P .fixed M p) :
    mapFixedTrunc31 H p m (cut P .fixed M p m x) =
      cut P l M p m (mapFixedPos31 H p x) :=
  rfl

theorem mapFixedTrunc_down31 (p : ℤ) {i j : ℕ} (h : i ≤ j)
    (x : Trunc P .fixed M p j) :
    Submodule.factor (layer_mono P (j:=l) (M:=M) (p:=p) h) (mapFixedTrunc31 H p j x) =
      mapFixedTrunc31 H p i (Submodule.factor (layer_mono P (j:=.fixed) (M:=M) (p:=p) h) x) := by
  obtain ⟨u, rfl⟩ := (layer P .fixed M p j).mkQ_surjective x
  rfl

theorem mapFixedTrunc_d31 (p : ℤ) (m : ℕ) (x : Trunc P .fixed M p m) :
    d P l M p m (mapFixedTrunc31 H p m x) =
      mapFixedTrunc31 H (p+1) m (d P .fixed M p m x) := by
  obtain ⟨u, rfl⟩ := (layer P .fixed M p m).mkQ_surjective x
  have e : D P l M p (mapFixedPos31 H p u) = mapFixedPos31 H (p+1) (D P .fixed M p u) := by
    apply Subtype.ext
    change dAt P l p (R u.val) = R (dAt P .fixed p u.val)
    exact (H.linear 1).chain p u.val
  change cut P l M (p+1) m (D P l M p (mapFixedPos31 H p u)) =
    cut P l M (p+1) m (mapFixedPos31 H (p+1) (D P .fixed M p u))
  exact congrArg (cut P l M (p+1) m) e

theorem mapFixedTrunc_b31 (p q : ℤ) (m : ℕ)
    (x : Trunc P .fixed M p m) (y : Trunc P .fixed M q m) :
    b P l M p q m (mapFixedTrunc31 H p m x) (mapFixedTrunc31 H q m y) =
      mapFixedTrunc31 H (p+q) m (b P .fixed M p q m x y) := by
  obtain ⟨u, rfl⟩ := (layer P .fixed M p m).mkQ_surjective x
  obtain ⟨v, rfl⟩ := (layer P .fixed M q m).mkQ_surjective y
  have e : B P l M p q (mapFixedPos31 H p u) (mapFixedPos31 H q v) =
      mapFixedPos31 H (p+q) (B P .fixed M p q u v) := by
    apply Subtype.ext
    change (B P l M p q (mapFixedPos31 H p u) (mapFixedPos31 H q v)).val =
      R (B P .fixed M p q u v).val
    rw [B_val, B_val]
    exact (H.brackets u.property v.property).symm
  change cut P l M (p+q) m (B P l M p q (mapFixedPos31 H p u) (mapFixedPos31 H q v)) =
    cut P l M (p+q) m (mapFixedPos31 H (p+q) (B P .fixed M p q u v))
  exact congrArg (cut P l M (p+q) m) e

theorem mapFixedTrunc_signedB31 (p q : ℤ) (m : ℕ)
    (x : Trunc P .fixed M (p+1) m) (y : Trunc P .fixed M (q+1) m) :
    ((Weight.χ k p • b P l M (p+1) (q+1) m) :
        Trunc P l M (p+1) m →ₗ[k] Trunc P l M (q+1) m →ₗ[k]
          Trunc P l M ((p+1)+(q+1)) m)
        (mapFixedTrunc31 H (p+1) m x) (mapFixedTrunc31 H (q+1) m y) =
      mapFixedTrunc31 H ((p+1)+(q+1)) m
        ((Weight.χ k p • b P .fixed M (p+1) (q+1) m) x y) := by
  simp only [LinearMap.smul_apply, map_smul, mapFixedTrunc_b31]

/-- The identity on fixed arrays, not a projection to the odd side. -/
abbrev fixedToOddTrunc31 (P : Palette k I) (M p : ℤ) (m : ℕ) :
    Trunc P .fixed M p m →ₗ[k] Trunc P .odd M p m :=
  mapFixedTrunc31 (inclusion_DR P M) p m

/-- The original literal restriction, not the inverse from cohomology. -/
abbrev fixedToEvenTrunc31 (P : Palette k I) (M p : ℤ) (m : ℕ) :
    Trunc P .fixed M p m →ₗ[k] Trunc P .even M p m :=
  mapFixedTrunc31 (literal_DR P M) p m

theorem fixedToOddTrunc_cut31 (P : Palette k I) (M p : ℤ) (m : ℕ)
    (x : Pos P .fixed M p) :
    fixedToOddTrunc31 P M p m (cut P .fixed M p m x) =
      cut P .odd M p m ⟨x.val, tail_include P x.property⟩ := by
  have e : mapFixedPos31 (inclusion_DR P M) p x =
      (⟨x.val, tail_include P x.property⟩ : Pos P .odd M p) := Subtype.ext rfl
  exact (mapFixedTrunc_cut31 (inclusion_DR P M) p m x).trans
    (congrArg (cut P .odd M p m) e)

theorem fixedToEvenTrunc_cut31 (P : Palette k I) (M p : ℤ) (m : ℕ)
    (x : Pos P .fixed M p) :
    fixedToEvenTrunc31 P M p m (cut P .fixed M p m x) =
      cut P .even M p m ⟨HigherReconstruction.OddRoof.Taylor.restrict P x.val,
        tail_literal P x.property⟩ := by
  have e : mapFixedPos31 (literal_DR P M) p x =
      (⟨HigherReconstruction.OddRoof.Taylor.restrict P x.val,
        tail_literal P x.property⟩ : Pos P .even M p) := Subtype.ext rfl
  exact (mapFixedTrunc_cut31 (literal_DR P M) p m x).trans
    (congrArg (cut P .even M p m) e)

#print axioms mapFixedTrunc_cut31
#print axioms mapFixedTrunc_down31
#print axioms mapFixedTrunc_d31
#print axioms mapFixedTrunc_b31
#print axioms mapFixedTrunc_signedB31
#print axioms fixedToOddTrunc_cut31
#print axioms fixedToEvenTrunc_cut31

end HigherReconstruction.OddRoof.Taylor.Prism.IntervalQuotient
end
