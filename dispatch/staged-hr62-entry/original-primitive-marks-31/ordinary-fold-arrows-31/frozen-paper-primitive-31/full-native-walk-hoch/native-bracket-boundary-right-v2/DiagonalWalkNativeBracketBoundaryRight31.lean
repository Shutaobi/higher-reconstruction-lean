import HigherReconstruction.DiagonalWalkNativeLowenCycles31
import HigherReconstruction.DiagonalWalkNativeLowenRegrade31
import HigherReconstruction.DiagonalWalkNativeBraceAdd31

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {p q : ℤ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

/-- Change of the second closed representative: the primitive is the
actual signed bracket, with its Koszul factor from the dg identity. -/
theorem nativeBracket_boundaryRight31 (Lw : LiteralLowenMuLaw31 L)
    (f : TermsAt L (p+1)) (g g' : TermsAt L (q+1))
    (hf : Multilinear f) (hfc : Closed f) (hg' : Multilinear g')
    (a : TermsAt L q) (ha : Multilinear a)
    (hh : ∀ {x y : S} {n : ℤ} (w : Walk L x y) (h : w.deg+(q+1)=n),
      g w h-g' w h=nativeTermsDiff31 a w h) :
    ∃ b : TermsAt L (p+q), Multilinear b ∧
      ∀ {x y : S} {n : ℤ} (w : Walk L x y) (h : w.deg+(p+q+1)=n),
        commutator f g w h-commutator f g' w h=nativeTermsDiff31 b w h := by
  obtain ⟨j,hj⟩ : ∃ j : ℤ, q=j+1 := ⟨q-1,by omega⟩
  subst q
  let u : TermsAt L (p+j+1) := fun w h => commutator (p:=p) (q:=j) f a w h
  let V : TermsAt L (p+j+1) := fun w h => nativeTermsTwist31 p u w h
  have hu : Multilinear u := by
    intro x y z d i n v w h
    exact Lw.bracketLinear p j f a hf ha v w h
  have hV : Multilinear V := by
    intro x y z d i n v w h
    exact nativeTermsTwist_multilinear31 p (f:=u) hu v w h
  have e : p+j+1=p+(j+1) := by omega
  have hrV : Multilinear (nativeTermsRegrade31 e V) := by
    intro x y z d i n v w h
    exact nativeTermsRegrade_multilinear31 e (f:=V) hV v w h
  refine ⟨(fun w h => nativeTermsRegrade31 e V w h),@hrV,?_⟩
  intro x y n w h
  have hin : @Eq (TermsAt L ((j+1)+1))
      (@nativeTermsAdd31 k _ S L ((j+1)+1) (@g) (@nativeTermsNeg31 k _ S L ((j+1)+1) (@g')))
      (@nativeTermsDiff31 k _ S L (j+1) (@a)) := by
    funext x y n w h
    exact (sub_eq_add_neg (g w h) (g' w h)).symm.trans (hh w h)
  have hz := (nativeTermsDiff_closed31 f).mp hfc
  have h0 : commutator (p:=p+1) (q:=j) (nativeTermsDiff31 f) a w
      (by omega : w.deg+((p+1)+j+1)=n)=0 := by
    rw [hz]
    exact commutatorNativeZeroLeft31 ha w (by omega)
  have hd := nativeTermsDiff_comm31 Lw f a hf ha w (by omega : w.deg+((p+j+1)+1)=n)
  rw [h0,zero_add] at hd
  let C := commutator f (nativeTermsDiff31 a) w h
  have hi : twist p (twist p C)=C := by by_cases hp : p % 2 = 0 <;> simp [twist,hp]
  calc
    _ = commutator f (nativeTermsAdd31 g (nativeTermsNeg31 g')) w h := by
      rw [commutatorNativeAddRight31 hf,Lw.negRight p (j+1) f g' hf hg']
      exact sub_eq_add_neg _ _
    _ = C := by rw [hin]
    _ = twist p (twist p C) := hi.symm
    _ = twist p (nativeTermsDiff31 u w (by omega)) := congrArg (twist p) hd.symm
    _ = nativeTermsDiff31 V w (by omega) := (nativeTermsDiff_twist_eval31 p u w _).symm
    _ = _ := (nativeTermsDiff_regrade31 e V w h).symm

#print axioms nativeBracket_boundaryRight31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
