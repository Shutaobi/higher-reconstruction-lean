import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialDoubledEndpoint31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenEllipsoidRawRead31
import Batteries.Tactic.OpenPrivate

/-! Wholly retained factors of the actual all-aerial real-face collar.
Cancel only the positive common outer dilation, on precisely the
membership subtype of the original retained factor. At the zero
normal scale this inner representative, not the vanishing raw
representative, supplies the candidate limit coordinate. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

open private cf31ARRTWClusterShape_affine31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWNestedOverlap31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (x : (cfRealNearInner31 F h).X (K:=ℝ)) (y : (cfRealNearOuter31 F h).X (K:=ℝ))

private theorem cf31A5AllAerialInternal_mem31 (hAll : F.aerials = Finset.univ)
    (i : Fin (b+1)) : i ∈ F.aerials := by
  rw [hAll]
  exact Finset.mem_univ i

/-- Exact inner points, on the original retained labels only. In
particular the reflected label is not independently chosen and no
outside label is assigned a dummy inner position. -/
def cf31A5AllAerialInternalDoublePoint31 (hAll : F.aerials = Finset.univ)
    (S : CF31ARRTWRetainedSubset31 b m)
    (hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j) :
    ↥S.val → ℝ × ℝ
  | ⟨.inl i,_⟩ =>
      cfRealFactorPoint31 (cfRealNearInner31 F h) x
        (.inl ((cfActualRealFaceLabels31 F).ia.symm ⟨i,cf31A5AllAerialInternal_mem31 F hAll i⟩))
  | ⟨.inr (.inl i),_⟩ =>
      bar (cfRealFactorPoint31 (cfRealNearInner31 F h) x
        (.inl ((cfActualRealFaceLabels31 F).ia.symm ⟨i,cf31A5AllAerialInternal_mem31 F hAll i⟩)))
  | ⟨.inr (.inr j),hj⟩ =>
      cfRealFactorPoint31 (cfRealNearInner31 F h) x
        (.inr ((cfActualRealFaceLabels31 F).ig.symm ⟨j,hS (.inr (.inr j)) hj⟩))

theorem cf31A5AllAerialInternalDoublePoint_affine31
    (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)
    (hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j)
    (j : ↥S.val) (r : ℝ) :
    cf31A5AllAerialRawDoubledCollar31 F h x y r j.val =
      (cfRealNearCenter31 F h y,0) + r • cf31A5AllAerialInternalDoublePoint31 F h x hAll S hS j := by
  let T := cfRealNearInner31 F h
  let c := cfRealNearCenter31 F h y
  rcases j with ⟨j,hj⟩
  rcases j with j | (j | j)
  · let u := cfRealFactorPoint31 T x
      (.inl ((cfActualRealFaceLabels31 F).ia.symm ⟨j,cf31A5AllAerialInternal_mem31 F hAll j⟩))
    change cfRealNearParentPoint31 F h x y r (.inl j) = (c,0) + r • u
    rw [cfRealNearParentAir_inner31 F h x y r j (cf31A5AllAerialInternal_mem31 F hAll j)]
    change (c+r*u.1,r*u.2) = (c+r*u.1,0+r*u.2)
    rw [zero_add]
  · let u := cfRealFactorPoint31 T x
      (.inl ((cfActualRealFaceLabels31 F).ia.symm ⟨j,cf31A5AllAerialInternal_mem31 F hAll j⟩))
    change bar (cfRealNearParentPoint31 F h x y r (.inl j)) = (c,0) + r • bar u
    rw [cfRealNearParentAir_inner31 F h x y r j (cf31A5AllAerialInternal_mem31 F hAll j)]
    change (c+r*u.1,-(r*u.2)) = (c+r*u.1,0+r*(-u.2))
    rw [zero_add,mul_neg]
  · have hground : j ∈ F.grounds := hS (.inr (.inr j)) hj
    let l := (cfActualRealFaceLabels31 F).ig.symm ⟨j,hground⟩
    let u := cfRealFactorPoint31 T x (.inr l)
    change ((cfRealNearParentPoint31 F h x y r (.inr j)).1,0) = (c,0) + r • u
    rw [cfRealNearParentGround_inner31 F h x y r j hground]
    change (c+r*u.1,(0:ℝ)) = (c+r*u.1,0+r*u.2)
    rw [show u.2 = 0 from cfRealFactorPoint_ground31 T x l,mul_zero,add_zero]

theorem cf31A5AllAerialInternalEllipsoid_openRead31
    (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)
    (hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j)
    (j : ↥S.val) (r : ℝ) (hr : 0 < r)
    (gaps : cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      x y (cfRealExactGroundMark31 F) r) :
    (cf31ARRTWOpenEllipsoid31 (cfRealActualNearConfig31 F h x y r hr gaps) S).val j =
      cf31ARRTWClusterShape31 (Finset.univ : Finset ↥S.val)
        (cf31A5AllAerialInternalDoublePoint31 F h x hAll S hS) j := by
  let σ : ↥S.val ↪ CFDoubleLabels31 b m := ⟨Subtype.val,Subtype.val_injective⟩
  let T : Finset ↥S.val := Finset.univ
  let z := cf31A5AllAerialInternalDoublePoint31 F h x hAll S hS
  let v := cf31A5AllAerialRawDoubledCollar31 F h x y r
  let c : ℝ × ℝ := (cfRealNearCenter31 F h y,0)
  have hmap : T.map σ = S.val := by
    ext i
    constructor
    · intro hi
      obtain ⟨t,_,ht⟩ := Finset.mem_map.mp hi
      change t.val = i at ht
      rw [← ht]
      exact t.property
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩
  have wrapped : (fun k : ↥S.val => v (σ k)) = (fun k => c + r • z k) :=
    funext (fun k => cf31A5AllAerialInternalDoublePoint_affine31 F h x y hAll S hS k r)
  have hnon : T.Nonempty := ⟨j, Finset.mem_univ j⟩
  calc
    _ = cf31ARRTWClusterShape31 S.val v j.val := by
      rw [cf31ARRTWOpenEllipsoid_rawRead31,
        ← cf31A5AllAerialRawDoubledCollar_positive31 F h x y r hr gaps]
    _ = cf31ARRTWClusterShape31 (T.map σ) v (σ j) :=
      congrArg (fun B : Finset (CFDoubleLabels31 b m) => cf31ARRTWClusterShape31 B v j.val) hmap.symm
    _ = cf31ARRTWClusterShape31 T (fun k => v (σ k)) j :=
      cf31ARRTWClusterShape_map31 T σ v j
    _ = cf31ARRTWClusterShape31 T z j := by
      rw [wrapped]
      exact cf31ARRTWClusterShape_affine31 T z c r hnon hr j

#print axioms cf31A5AllAerialInternalDoublePoint_affine31
#print axioms cf31A5AllAerialInternalEllipsoid_openRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
