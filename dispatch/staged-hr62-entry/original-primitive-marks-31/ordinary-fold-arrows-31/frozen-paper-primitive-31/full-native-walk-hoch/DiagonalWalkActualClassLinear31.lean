import HigherReconstruction.DiagonalWalkActualClasses31

/-! Actual linearity of the literal quotient class, read coefficientwise
on the original full carrier. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {r : ℤ}
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 145000

theorem actualWalkClass31_add_read (c d e : Cycle L r)
    (h : ∀ {x y : S} {n : ℤ} (w : Walk L x y) (h : w.deg+r=n), e.terms w h=c.terms w h+d.terms w h) :
    actualWalkClass31 e=actualWalkClass31 c+actualWalkClass31 d := by
  have he : actualWalkCycle31 e=actualWalkCycle31 c+actualWalkCycle31 d := by
    apply Subtype.ext
    apply Subtype.ext
    funext x y w
    exact h w rfl
  simp only [actualWalkClass31,he,map_add]

theorem actualWalkClass31_smul_read (a : k) (c d : Cycle L r)
    (h : ∀ {x y : S} {n : ℤ} (w : Walk L x y) (h : w.deg+r=n), d.terms w h=a • c.terms w h) :
    actualWalkClass31 d=a • actualWalkClass31 c := by
  have hd : actualWalkCycle31 d=a • actualWalkCycle31 c := by
    apply Subtype.ext
    apply Subtype.ext
    funext x y w
    exact h w rfl
  simp only [actualWalkClass31,hd,map_smul]

#print axioms actualWalkClass31_add_read
#print axioms actualWalkClass31_smul_read
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
