import HigherReconstruction.DiagonalWalkNativeHochArityGaugeInsertion31

/-! The parity normalization commutes with the complete literal
ending scan, because a consumed arrow is moved without duplication. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d : S} {p q n : ℤ}
variable {f : TermsAt L (p+1)} {g : TermsAt L (q+1)}
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 153000

theorem nativeHochArityGauge_endings31 (hf : Multilinear f)
    (v : Walk L d z) (w : Walk L x y) :
    ∀ (u : Walk L y d) (h : v.deg+u.deg+w.deg+(p+q+1)=n),
    endings (nativeHochArityGauge31 f) (nativeHochArityGauge31 g) v u w h =
      twist (p+q+1-((nativeHochWalkLength31 v : ℤ)+(nativeHochWalkLength31 u : ℤ)+(nativeHochWalkLength31 w : ℤ)))
        (endings f g v u w h) := by
  induction w with
  | nil =>
      intro u h
      exact nativeHochArityGauge_insertion31 g hf v u (.nil x) h
  | @cons y t i a w ih =>
      intro u h
      let u' := u.append (.cons a (.nil y))
      have h' : v.deg+u'.deg+w.deg+(p+q+1)=n := by
        dsimp only [u']
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      let s := p+q+1-((nativeHochWalkLength31 v : ℤ)+(nativeHochWalkLength31 u : ℤ)+
        (nativeHochWalkLength31 (cons a w) : ℤ))
      have hs : p+q+1-((nativeHochWalkLength31 v : ℤ)+(nativeHochWalkLength31 u' : ℤ)+(nativeHochWalkLength31 w : ℤ))=s := by
        dsimp only [s,u']
        simp only [nativeHochWalkLength_append31,nativeHochWalkLength_cons31,nativeHochWalkLength_nil31,
          Nat.cast_add,Nat.cast_one,Nat.cast_zero]
        omega
      have hR := ih u' h'
      rw [hs] at hR
      calc
        _ = insertionTerm31 (nativeHochArityGauge31 f) (nativeHochArityGauge31 g) v u (.cons a w) h+
              endings (nativeHochArityGauge31 f) (nativeHochArityGauge31 g) v u' w h' :=
          endings_cons (nativeHochArityGauge31 f) (nativeHochArityGauge31 g) v u a w h
        _ = twist s (insertionTerm31 f g v u (.cons a w) h)+twist s (endings f g v u' w h') :=
          congrArg₂ (·+·) (nativeHochArityGauge_insertion31 g hf v u (.cons a w) h) hR
        _ = twist s (insertionTerm31 f g v u (.cons a w) h+endings f g v u' w h') :=
          (nativeTwist_add31 s _ _).symm
        _ = _ := congrArg (twist s) (endings_cons f g v u a w h).symm

#print axioms nativeHochArityGauge_endings31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
