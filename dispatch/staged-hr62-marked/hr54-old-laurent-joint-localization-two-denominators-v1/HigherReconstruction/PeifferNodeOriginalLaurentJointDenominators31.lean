import HigherReconstruction.PeifferNodeLiteralOverlapLocalization31

/-! Ordinary denominator comparisons in one localization of the literal
old Laurent ring. These are the two coefficient-fraction maps; no graded
Rees object, scheme gluing, or global sections are used. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u

private def nodeOldJointPower31 {A : Type*} [CommMonoid A] (a : A)
    (n : ℕ) : Submonoid.powers a := ⟨a ^ n,⟨n,rfl⟩⟩

private theorem nodeOldAwayLegFraction31 {A B K : Type*}
    [CommSemiring A] [CommSemiring B] [CommSemiring K] [Algebra A B] [Algebra A K]
    (x y d : A) [IsLocalization.Away x B] [IsLocalization.Away d K]
    (f : B →+* K) (hf : ∀ a : A, f (algebraMap A B a) = algebraMap A K a)
    (hd : d = x*y) (a : A) (n : ℕ) :
    f (IsLocalization.mk' B a (nodeOldJointPower31 x n)) =
      IsLocalization.mk' K (a*y^n) (nodeOldJointPower31 d n) := by
  let v : B := IsLocalization.mk' B a (nodeOldJointPower31 x n)
  have hv : v * algebraMap A B (x^n) = algebraMap A B a :=
    IsLocalization.mk'_spec B a (nodeOldJointPower31 x n)
  have hfx : f v * algebraMap A K (x^n) = algebraMap A K a := by
    simpa only [map_mul,hf] using congrArg f hv
  apply (IsLocalization.eq_mk'_iff_mul_eq (S := K)).2
  change f v * algebraMap A K (d^n) = algebraMap A K (a*y^n)
  have hdenom : algebraMap A K (d^n) =
      algebraMap A K (x^n) * algebraMap A K (y^n) := by
    rw [hd,mul_pow,map_mul]
  rw [hdenom,←mul_assoc,hfx,←map_mul]

variable (k : Type u) [Field k]

abbrev LiteralNodeOldLaurentJointAway31 := Localization.Away (U k * W k)

def literalNodeOldLaurentULeg31 : Localization.Away (U k) →+* LiteralNodeOldLaurentJointAway31 k :=
  IsLocalization.Away.awayToAwayRight (U k) (W k)

def literalNodeOldLaurentWLeg31 : Localization.Away (W k) →+* LiteralNodeOldLaurentJointAway31 k :=
  IsLocalization.Away.awayToAwayLeft (W k) (U k)

/-- In the actual old common coefficient ring, enlarge Uⁿ denominators
by the matching old Wⁿ factor, using the specified U leg. -/
theorem literalNodeOldLaurentUJointFraction31 (a : Laurent k) (n : ℕ) :
    literalNodeOldLaurentULeg31 k (IsLocalization.mk' (Localization.Away (U k)) a
      (nodeOldJointPower31 (U k) n)) =
      IsLocalization.mk' (LiteralNodeOldLaurentJointAway31 k) (a * W k ^ n)
        (nodeOldJointPower31 (U k * W k) n) :=
  nodeOldAwayLegFraction31 (U k) (W k) (U k * W k) (literalNodeOldLaurentULeg31 k)
    (fun b => IsLocalization.Away.awayToAwayRight_eq (U k) (W k) b) rfl a n

/-- The symmetric restriction ends in the SAME ordinary localization. -/
theorem literalNodeOldLaurentWJointFraction31 (a : Laurent k) (n : ℕ) :
    literalNodeOldLaurentWLeg31 k (IsLocalization.mk' (Localization.Away (W k)) a
      (nodeOldJointPower31 (W k) n)) =
      IsLocalization.mk' (LiteralNodeOldLaurentJointAway31 k) (a * U k ^ n)
        (nodeOldJointPower31 (U k * W k) n) :=
  nodeOldAwayLegFraction31 (W k) (U k) (U k * W k) (literalNodeOldLaurentWLeg31 k)
    (fun b => IsLocalization.Away.awayToAwayLeft_eq (W k) (U k) b)
    (mul_comm _ _) a n

/-- W/U on the exact U leg is the archived T chart atom, read into K. -/
theorem literalNodeOldLaurentJointTRead31 :
    literalNodeOldLaurentULeg31 k (IsLocalization.mk' (Localization.Away (U k)) (W k)
      (nodeOldJointPower31 (U k) 1)) =
      algebraMap (Laurent k) (LiteralNodeOldLaurentJointAway31 k) (literalNodeTInU31 k).val := by
  rw [literalNodeOldLaurentUJointFraction31 k]
  symm
  apply (IsLocalization.eq_mk'_iff_mul_eq (S := LiteralNodeOldLaurentJointAway31 k)).2
  change (algebraMap (Laurent k) (LiteralNodeOldLaurentJointAway31 k) (T k)) *
    algebraMap (Laurent k) (LiteralNodeOldLaurentJointAway31 k) ((U k * W k)^1) =
      algebraMap (Laurent k) (LiteralNodeOldLaurentJointAway31 k) (W k * W k^1)
  simp only [pow_one,←map_mul]
  apply congrArg (algebraMap (Laurent k) (LiteralNodeOldLaurentJointAway31 k))
  calc
    T k * (U k * W k) = (U k * T k) * W k := by ac_rfl
    _ = W k * W k := by rw [UT]

/-- U/W on the exact W leg is the archived J chart atom, read into K. -/
theorem literalNodeOldLaurentJointJRead31 :
    literalNodeOldLaurentWLeg31 k (IsLocalization.mk' (Localization.Away (W k)) (U k)
      (nodeOldJointPower31 (W k) 1)) =
      algebraMap (Laurent k) (LiteralNodeOldLaurentJointAway31 k) (literalNodeJInW31 k).val := by
  rw [literalNodeOldLaurentWJointFraction31 k]
  symm
  apply (IsLocalization.eq_mk'_iff_mul_eq (S := LiteralNodeOldLaurentJointAway31 k)).2
  change (algebraMap (Laurent k) (LiteralNodeOldLaurentJointAway31 k) (J k)) *
    algebraMap (Laurent k) (LiteralNodeOldLaurentJointAway31 k) ((U k * W k)^1) =
      algebraMap (Laurent k) (LiteralNodeOldLaurentJointAway31 k) (U k * U k^1)
  simp only [pow_one,←map_mul]
  apply congrArg (algebraMap (Laurent k) (LiteralNodeOldLaurentJointAway31 k))
  calc
    J k * (U k * W k) = (W k * J k) * U k := by ac_rfl
    _ = U k * U k := by rw [WJ]

#print axioms literalNodeOldLaurentUJointFraction31
#print axioms literalNodeOldLaurentWJointFraction31
#print axioms literalNodeOldLaurentJointTRead31
#print axioms literalNodeOldLaurentJointJRead31
end HigherReconstruction.ResidueDual.Node.Cech
end
