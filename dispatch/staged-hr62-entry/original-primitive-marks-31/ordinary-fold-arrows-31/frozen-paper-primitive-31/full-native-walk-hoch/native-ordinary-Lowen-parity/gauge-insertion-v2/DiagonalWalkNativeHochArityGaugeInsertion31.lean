import HigherReconstruction.DiagonalWalkNativeHochArityGauge31

/-! The parity normalization preserves the literal insertion on the
same Walk: the outer arity falls by one and the inserted arity is added. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d : S} {p q n : ℤ}
set_option maxHeartbeats 1470000
set_option synthInstance.maxHeartbeats 153000

theorem nativeHochArityGauge_insertion31
    {f : TermsAt L (p+1)} (g : TermsAt L (q+1)) (hf : Multilinear f)
    (v : Walk L d z) (u : Walk L y d) (w : Walk L x y)
    (h : v.deg+u.deg+w.deg+(p+q+1)=n) :
    insertionTerm31 (nativeHochArityGauge31 f) (nativeHochArityGauge31 g) v u w h =
      twist (p+q+1-((nativeHochWalkLength31 v : ℤ)+(nativeHochWalkLength31 u : ℤ)+(nativeHochWalkLength31 w : ℤ)))
        (insertionTerm31 f g v u w h) := by
  let p' := p+1-((nativeHochWalkLength31 v+(nativeHochWalkLength31 w+1) : ℕ) : ℤ)
  let q' := q+1-(nativeHochWalkLength31 u : ℤ)
  let j := u.deg+(q+1)
  let a : (L.hom y d).X j := g u rfl
  have hS : v.deg+(j-1+w.deg)+(p+1)=n := by dsimp [j];omega
  have hl : nativeHochWalkLength31 (v.append (.cons (twist q' a) w))=
      nativeHochWalkLength31 v+(nativeHochWalkLength31 w+1) := by
    rw [nativeHochWalkLength_append31,nativeHochWalkLength_cons31]
  have hs : p'+q'=
      p+q+1-((nativeHochWalkLength31 v : ℤ)+(nativeHochWalkLength31 u : ℤ)+(nativeHochWalkLength31 w : ℤ)) := by
    dsimp only [p',q']
    simp only [Nat.cast_add,Nat.cast_one]
    omega
  calc
    _ = twist p' (Slot f v w hS (twist q' a)) := by
      change twist (p+1-(nativeHochWalkLength31 (v.append (.cons (twist q' a) w)) : ℤ))
        (Slot f v w hS (twist q' a))=_
      rw [hl]
    _ = twist p' (twist q' (Slot f v w hS a)) :=
      congrArg (twist p') (slot_twist31 hf v w hS q' a)
    _ = _ := by
      rw [nativeTwist_comp31,hs]
      exact congrArg (twist _)
        (insertionSlot_regrade31 f g v u w h (rfl : u.deg+(q+1)=j) hS)

#print axioms nativeHochArityGauge_insertion31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
