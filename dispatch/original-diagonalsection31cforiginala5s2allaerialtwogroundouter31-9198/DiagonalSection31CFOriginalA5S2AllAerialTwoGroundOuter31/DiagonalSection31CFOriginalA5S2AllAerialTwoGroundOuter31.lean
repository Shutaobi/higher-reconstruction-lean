import HigherReconstruction.HRMarkedCFRealActualParentConfNear31
import Mathlib.Data.Real.Basic

/-! Actual all-aerial Type-(a) collar in CF's first-aerial gauge.
When the outside has no aerial vertices, the original clean factor
is necessarily the ordered two-ground point. The same literal
insertion then preserves the normalized inner coordinates and sends
the unique outside real label to `(-1)^before / ρ`. This includes the
empty inner ground block: no internal real anchor is needed.
This is an open collar readback, not a compactification or Stokes law. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

private theorem cf31A5FirstFactorPoint31 {a n : ℕ}
    (B : Factor a n) (x : B.X (K:=ℝ)) (i : Fin a) (hi : i.val = 0) :
    cfRealFactorPoint31 B x (.inl i) = (0,1) := by
  cases B with
  | ground => exact Fin.elim0 i
  | graph G =>
    have e : i = 0 := Fin.ext hi
    subst i
    rfl

private theorem cf31A5ZeroAirFactorGround31 {a n : ℕ}
    (B : Factor a n) (x : B.X (K:=ℝ)) (ha : a = 0) (i : Fin n) :
    n = 2 ∧ (cfRealFactorPoint31 B x (.inr i)).1 = (i.val : ℝ) := by
  cases B with
  | ground => exact ⟨rfl,rfl⟩
  | graph G => omega

theorem cf31A5AllAerialTwoGroundOuter_normalizedRead31
    {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
    (x : (cfRealNearInner31 F h).X (K:=ℝ)) (y : (cfRealNearOuter31 F h).X (K:=ℝ))
    (hAll : F.aerials = Finset.univ) (s : ℝ) (hs : 0 < s)
    (gaps : cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      x y (cfRealExactGroundMark31 F) s) :
    let U := cfRealActualNearConfig31 F h x y s hs gaps
    let Φ := cfNormalizeAffineRaw31 U
    (∀ i : Fin (b+1), ∀ hi : i ∈ F.aerials, aerial Φ i =
      cfRealFactorPoint31 (cfRealNearInner31 F h) x
        (.inl ((cfActualRealFaceLabels31 F).ia.symm ⟨i,hi⟩))) ∧
    (∀ j : Fin m, ∀ hj : j ∈ F.grounds, Φ (.inr j) =
      (cfRealFactorPoint31 (cfRealNearInner31 F h) x
        (.inr ((cfActualRealFaceLabels31 F).ig.symm ⟨j,hj⟩))).1) ∧
    (∀ j : {j : Fin m // j ∉ F.grounds},
      Φ (.inr j.val) = (-1 : ℝ)^F.before / s) := by
  intro U Φ
  let S := cfRealNearInner31 F h
  let T := cfRealNearOuter31 F h
  let q := cfRealNearCenter31 F h y
  have all (i : Fin (b+1)) : i ∈ F.aerials := by
    rw [hAll]
    exact Finset.mem_univ _
  have a0 : b+1-F.aerials.card = 0 := by
    rw [hAll,Finset.card_univ,Fintype.card_fin,Nat.sub_self]
  let E : Fin F.aerials.card ≃o ↥F.aerials := F.aerials.orderIsoOfFin rfl
  let i₀ : Fin F.aerials.card := ⟨0,Finset.card_pos.mpr ⟨0,all 0⟩⟩
  let p₀ : ↥F.aerials := ⟨0,all 0⟩
  have first : ((cfActualRealFaceLabels31 F).ia.symm p₀).val = 0 := by
    change (E.symm p₀).val = 0
    have hp : p₀ ≤ E i₀ := by
      change (0 : Fin (b+1)) ≤ (E i₀).val
      exact Fin.zero_le _
    have le : E.symm p₀ ≤ E.symm (E i₀) := E.symm.monotone hp
    rw [E.symm_apply_apply] at le
    change (E.symm p₀).val ≤ 0 at le
    exact Nat.eq_zero_of_le_zero le
  have rawAir (i : Fin (b+1)) (hi : i ∈ F.aerials) :
      U.air i = cfAffinePoint31 q s
        (cfRealFactorPoint31 S x (.inl ((cfActualRealFaceLabels31 F).ia.symm ⟨i,hi⟩))) :=
    cfRealNearParentAir_inner31 F h x y s i hi
  have rawFirst : U.air 0 = (q,s) := by
    rw [rawAir 0 (all 0)]
    rw [cf31A5FirstFactorPoint31 S x _ first]
    simp [cfAffinePoint31]
  have outsize : m-F.grounds.card+1 = 2 :=
    (cf31A5ZeroAirFactorGround31 T y a0 (cfRealExactGroundMark31 F)).1
  have qRead : q = (F.before : ℝ) := by
    change (cfRealFactorPoint31 T y (.inr (cfRealExactGroundMark31 F))).1 = _
    rw [(cf31A5ZeroAirFactorGround31 T y a0 (cfRealExactGroundMark31 F)).2,
      cfRealExactGroundMark_rank31]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    change aerial (cfNormalizeAffineRaw31 U) i = _
    rw [cfNormalizeAffineAerial31,rawFirst,rawAir i hi]
    exact cfAffine_normalize_restored31 q s hs.ne' _
  · intro j hj
    let v := cfRealFactorPoint31 S x
      (.inr ((cfActualRealFaceLabels31 F).ig.symm ⟨j,hj⟩))
    change (U.real j - (U.air 0).1) / (U.air 0).2 = v.1
    have hr : U.real j = q+s*v.1 := cfRealNearParentGround_inner31 F h x y s j hj
    rw [rawFirst,hr]
    exact congrArg Prod.fst (cfAffine_normalize_restored31 q s hs.ne' v)
  · intro j
    let l := cfRealExactGroundOutside31 F j
    have hr : U.real j.val = (l.val : ℝ) :=
      (cfRealNearParentGround_outer31 F h x y s j.val j.property).trans
        (cf31A5ZeroAirFactorGround31 T y a0 l).2
    have rank : l.val ≠ F.before := (cfRealExactGroundOutside_rank31 F j).1
    have llt : l.val < 2 := lt_of_lt_of_le l.isLt outsize.le
    have qlt : F.before < 2 := by
      rw [← cfRealExactGroundMark_rank31 F]
      exact lt_of_lt_of_le (cfRealExactGroundMark31 F).isLt outsize.le
    have parity : (l.val : ℝ) - (F.before : ℝ) = (-1 : ℝ)^F.before := by
      have e : F.before = 0 ∨ F.before = 1 := by omega
      rcases e with e | e
      · have f : l.val = 1 := by omega
        simp [e,f]
      · have f : l.val = 0 := by omega
        simp [e,f]
    change (U.real j.val - (U.air 0).1) / (U.air 0).2 = _
    rw [hr,rawFirst]
    change ((l.val : ℝ)-q) / s = _
    rw [qRead,parity]

#print axioms cf31A5AllAerialTwoGroundOuter_normalizedRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
