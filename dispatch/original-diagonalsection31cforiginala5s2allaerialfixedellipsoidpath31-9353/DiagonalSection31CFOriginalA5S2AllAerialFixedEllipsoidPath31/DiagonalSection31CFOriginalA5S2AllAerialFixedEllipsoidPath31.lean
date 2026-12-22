import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInternalEllipsoid31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialMixedEllipsoidExtension31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialRetainedClassify31

/-! The moment-one factors on the literal fixed-configuration real
collar, including its zero normal coordinate. Every output is on the
same labelled retained subtype as the positive all-subset map. An
internal factor drops the outer scale before evaluation; a mixed
factor keeps the true surviving outer gap. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped BigOperators Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (x : (cfRealNearInner31 F h).X (K:=ℝ)) (y : (cfRealNearOuter31 F h).X (K:=ℝ))

abbrev cf31A5AllAerialCollarAdmissible31 (r : ℝ) :=
  cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
    x y (cfRealExactGroundMark31 F) r

theorem cf31A5AllAerialMixedCollarRadius_pos31
    (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)
    (hM : ∃ i : ↥S.val, cf31A5AllAerialCollarClusterLabel31 F i.val ∧
      ∃ j : {k : Fin m // k ∉ F.grounds}, .inr (.inr j.val) ∈ S.val)
    (r : ℝ) (hr : 0 ≤ r)
    (gaps : 0 < r → cf31A5AllAerialCollarAdmissible31 F h x y r) :
    0 < cf31ARRTWClusterRadius31 S.val
      (cf31A5AllAerialRawDoubledCollar31 F h x y r) := by
  rcases lt_or_eq_of_le hr with hp | he
  · rw [cf31A5AllAerialRawDoubledCollar_positive31 F h x y r hp (gaps hp)]
    exact cf31ARRTWClusterRadius_pos31 S.val S.property _
      (cf31DoubleOpenPoint_injective (cfRealActualNearConfig31 F h x y r hp (gaps hp)))
  · subst r
    obtain ⟨i,hi,j,hj⟩ := hM
    exact cf31A5AllAerialRawDoubledCollar_zeroMixedRadius31 F h x y hAll S i hi j hj

def cf31A5AllAerialCollarFactorCoordinates31
    (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)
    (r : ℝ) (j : ↥S.val) : ℝ × ℝ :=
  if hS : ∀ k ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F k then
    cf31ARRTWClusterShape31 (Finset.univ : Finset ↥S.val)
      (cf31A5AllAerialInternalDoublePoint31 F h x hAll S hS) j
  else cf31A5AllAerialMixedEllipsoidExtension31 F h x y S j r

theorem cf31A5AllAerialCollarFactorCoordinates_positiveRead31
    (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)
    (r : ℝ) (hr : 0 < r) (gaps : cf31A5AllAerialCollarAdmissible31 F h x y r) (j : ↥S.val) :
    cf31A5AllAerialCollarFactorCoordinates31 F h x y hAll S r j =
      (cf31ARRTWOpenEllipsoid31 (cfRealActualNearConfig31 F h x y r hr gaps) S).val j := by
  by_cases hS : ∀ k ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F k
  · simp only [cf31A5AllAerialCollarFactorCoordinates31,dif_pos hS]
    exact (cf31A5AllAerialInternalEllipsoid_openRead31 F h x y hAll S hS j r hr gaps).symm
  · simp only [cf31A5AllAerialCollarFactorCoordinates31,dif_neg hS]
    exact cf31A5AllAerialMixedEllipsoidExtension_openRead31 F h x y S j r hr gaps

private theorem cf31A5AllAerialCollarFactor_moments31
    (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (gaps₀ : cf31A5AllAerialCollarAdmissible31 F h x y r₀)
    (r : ℝ) (hr : 0 ≤ r) (gaps : 0 < r → cf31A5AllAerialCollarAdmissible31 F h x y r) :
    let w := cf31A5AllAerialCollarFactorCoordinates31 F h x y hAll S r
    (∑ j, (w j).1) = 0 ∧ (∑ j, (w j).2) = 0 ∧
      (∑ j, ((w j).1^2+(w j).2^2)) = 1 := by
  dsimp only
  by_cases hS : ∀ k ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F k
  · let W := cf31ARRTWOpenEllipsoid31 (cfRealActualNearConfig31 F h x y r₀ hr₀ gaps₀) S
    have he : cf31A5AllAerialCollarFactorCoordinates31 F h x y hAll S r = W.val := by
      funext j
      simp only [cf31A5AllAerialCollarFactorCoordinates31,dif_pos hS]
      exact (cf31A5AllAerialInternalEllipsoid_openRead31 F h x y hAll S hS j r₀ hr₀ gaps₀).symm
    rw [he]
    exact W.property
  · have hM : ∃ i : ↥S.val, cf31A5AllAerialCollarClusterLabel31 F i.val ∧
        ∃ j : {k : Fin m // k ∉ F.grounds}, .inr (.inr j.val) ∈ S.val :=
      (cf31A5AllAerialRetainedSubset_classify31 F h y hAll S).resolve_left hS
    let z := cf31A5AllAerialRawDoubledCollar31 F h x y r
    let w := cf31ARRTWClusterShape31 S.val z
    have hB : S.val.Nonempty := Finset.card_pos.mp (lt_trans Nat.zero_lt_one S.property)
    have hradius : 0 < cf31ARRTWClusterRadius31 S.val z :=
      cf31A5AllAerialMixedCollarRadius_pos31 F h x y hAll S hM r hr gaps
    have hm := cf31ARRTWClusterShape_moments31 S.val hB z hradius
    have he : cf31A5AllAerialCollarFactorCoordinates31 F h x y hAll S r =
        (fun j : ↥S.val => w j.val) := by
      funext j
      simp only [cf31A5AllAerialCollarFactorCoordinates31,dif_neg hS]
      rfl
    rw [he]
    constructor
    · change (∑ j ∈ S.val.attach, (w j.val).1) = 0
      exact (Finset.sum_attach S.val (fun j => (w j).1)).trans hm.1
    · constructor
      · change (∑ j ∈ S.val.attach, (w j.val).2) = 0
        exact (Finset.sum_attach S.val (fun j => (w j).2)).trans hm.2.1
      · change (∑ j ∈ S.val.attach, ((w j.val).1^2+(w j.val).2^2)) = 1
        exact (Finset.sum_attach S.val (fun j => (w j).1^2+(w j).2^2)).trans hm.2.2

/-- The actual fixed inner/outer collar, over one common sufficiently
small positive scale interval supplied by the original gap lemma. -/
def cf31A5AllAerialFixedEllipsoidPath31
    (hAll : F.aerials = Finset.univ) (δ : ℝ) (hδ : 0 < δ)
    (gaps : ∀ r : ℝ, 0 < r → r < δ → cf31A5AllAerialCollarAdmissible31 F h x y r)
    (r : Set.Ico (0:ℝ) δ) (S : CF31ARRTWRetainedSubset31 b m) :
    CF31ARRTWEllipsoid (↥S.val) := by
  have hp : 0 < δ / 2 := half_pos hδ
  have hl : δ / 2 < δ := half_lt_self hδ
  exact ⟨cf31A5AllAerialCollarFactorCoordinates31 F h x y hAll S r.val,
    cf31A5AllAerialCollarFactor_moments31 F h x y hAll S
      (δ/2) hp (gaps _ hp hl) r.val r.property.1 (fun hr => gaps _ hr r.property.2)⟩

theorem cf31A5AllAerialFixedEllipsoidPath_at31
    (hAll : F.aerials = Finset.univ) (δ : ℝ) (hδ : 0 < δ)
    (gaps : ∀ r : ℝ, 0 < r → r < δ → cf31A5AllAerialCollarAdmissible31 F h x y r)
    (r : Set.Ico (0:ℝ) δ) (S : CF31ARRTWRetainedSubset31 b m) (j : ↥S.val) :
    (cf31A5AllAerialFixedEllipsoidPath31 F h x y hAll δ hδ gaps r S).val j =
      cf31A5AllAerialCollarFactorCoordinates31 F h x y hAll S r.val j := rfl

theorem cf31A5AllAerialFixedEllipsoidPath_positiveRead31
    (hAll : F.aerials = Finset.univ) (δ : ℝ) (hδ : 0 < δ)
    (gaps : ∀ r : ℝ, 0 < r → r < δ → cf31A5AllAerialCollarAdmissible31 F h x y r)
    (r : Set.Ico (0:ℝ) δ) (hr : 0 < r.val) :
    cf31A5AllAerialFixedEllipsoidPath31 F h x y hAll δ hδ gaps r =
      cf31ARRTWOpenEllipsoid31 (cfRealActualNearConfig31 F h x y r.val hr
        (gaps r.val hr r.property.2)) := by
  funext S
  apply Subtype.ext
  funext j
  exact (cf31A5AllAerialFixedEllipsoidPath_at31 F h x y hAll δ hδ gaps r S j).trans
    (cf31A5AllAerialCollarFactorCoordinates_positiveRead31 F h x y hAll S r.val hr
      (gaps r.val hr r.property.2) j)

#print axioms cf31A5AllAerialMixedCollarRadius_pos31
#print axioms cf31A5AllAerialCollarFactorCoordinates_positiveRead31
#print axioms cf31A5AllAerialFixedEllipsoidPath31
#print axioms cf31A5AllAerialFixedEllipsoidPath_at31
#print axioms cf31A5AllAerialFixedEllipsoidPath_positiveRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
