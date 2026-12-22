import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeLocalN
import HigherReconstruction.DiagonalBRTVBoundedQuotientOuterMixedPairN

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

def dmDelta (q : ℤ) (i : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2)) :
    Homogeneous i.1.val B ((q+1)+1-i.2) :=
  regrade (show (q+1-i.2)+1 = (q+1)+1-i.2 by omega) (delta (q+1-i.2) g)

theorem dmDelta_shift (q : ℤ) (i : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2)) :
    dmDelta K (q+1) (mmNext K i) (mmShift K q i g) =
      mmShift K (q+1) i (dmDelta K q i g) := by
  simp only [dmDelta, mmShift, delta_regrade_word, regrade_regrade_word]

theorem dmAdjacent (n : ℕ) (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (h : Homogeneous j.1.val i.1.val (i.2+1-j.2))
    (v : (block k K A n j.1.val j.2 : Type (u+1))) :
    let c := q+1-i.2
    degreeSign k c • mmPush k K n ((q+1)+1) j (dmDelta K (q+1) j (mmJoin K q i j g h)) v +
    (degreeSign k (c+1) • mmPush k K n ((q+1)+1) j (mmJoin K (q+1) i j (dmDelta K q i g) h) v +
    (degreeSign k (c-1) * degreeSign k c) •
      mmPush k K n ((q+1)+1) j (mmJoin K (q+1) (mmNext K i) j (mmShift K q i g) (dmDelta K i.2 j h)) v) = 0 := by
  dsimp only
  let c := q+1-i.2
  let b := i.2+1-j.2
  let e : (b+c)+1 = ((q+1)+1)+1-j.2 := by dsimp [b,c]; omega
  have h₀ : dmDelta K (q+1) j (mmJoin K q i j g h) = regrade e (delta (b+c) (compose g h)) := by
    simp only [dmDelta, mmJoin, delta_regrade_word, regrade_regrade_word]
    rfl
  have h₁ : mmJoin K (q+1) i j (dmDelta K q i g) h =
      regrade (show b+(c+1) = ((q+1)+1)+1-j.2 by dsimp [b,c]; omega) (compose (delta c g) h) := by
    simp only [dmDelta, mmJoin, compose_regrade_outer_word, regrade_regrade_word]
    rfl
  have h₂ : mmJoin K (q+1) (mmNext K i) j (mmShift K q i g) (dmDelta K i.2 j h) =
      regrade (show (b+1)+c = ((q+1)+1)+1-j.2 by dsimp [b,c]; omega) (compose g (delta b h)) := by
    simp only [mmShift, dmDelta, mmJoin, compose_regrade_outer_word,
      compose_regrade_inner_word, regrade_regrade_word]
    rfl
  rw [h₀, h₁, h₂]
  exact outerMixed_pairN k K (A:=A) (B:=B) n ((q+1)+1) j e g h v

#print axioms dmDelta_shift
#print axioms dmAdjacent
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
