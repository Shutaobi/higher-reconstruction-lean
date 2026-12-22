import HigherReconstruction.DiagonalWalkFaces

/-! The two signs in one adjacent-anchor slide, proved entirely in
the fixed coefficient group. The coefficient reads are supplied
separately, not inferred from a class equality. -/
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights

theorem nativeAdjacentSeamSignPair31 {A : Type*} [AddCommGroup A]
    (a b i j : ℤ) (x y z : A) (ea : a=i-1) (eb : b=j)
    (e₁ : x=twist i z) (e₂ : y=twist j z) :
    twist a x + twist b y = 0 := by
  subst a
  subst b
  subst x
  subst y
  have h₁ : twist (i-1) (twist i z) = -z := by
    by_cases hi : i%2=0
    · have h' : (i-1)%2≠0 := by omega
      simp [twist,hi,h']
    · have h' : (i-1)%2=0 := by omega
      simp [twist,hi,h']
  have h₂ : twist j (twist j z) = z := by
    by_cases hj : j%2=0 <;> simp [twist,hj]
  rw [h₁,h₂,neg_add_cancel]

#print axioms nativeAdjacentSeamSignPair31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
