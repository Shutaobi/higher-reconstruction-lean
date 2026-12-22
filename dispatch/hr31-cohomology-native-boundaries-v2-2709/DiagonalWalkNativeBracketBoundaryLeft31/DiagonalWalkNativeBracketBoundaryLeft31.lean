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

/-- Change of the first closed representative by its actual coboundary
gives the actual coboundary of the displayed first-brace bracket. -/
theorem nativeBracket_boundaryLeft31 (Lw : LiteralLowenMuLaw31 L)
    (f f' : TermsAt L (p+1)) (g : TermsAt L (q+1)) (hf' : Multilinear f')
    (hg : Multilinear g) (hgc : Closed g) (a : TermsAt L p) (ha : Multilinear a)
    (hh : ∀ {x y : S} {n : ℤ} (w : Walk L x y) (h : w.deg+(p+1)=n),
      f w h-f' w h=nativeTermsDiff31 a w h) :
    ∃ b : TermsAt L (p+q), Multilinear b ∧
      ∀ {x y : S} {n : ℤ} (w : Walk L x y) (h : w.deg+(p+q+1)=n),
        commutator f g w h-commutator f' g w h=nativeTermsDiff31 b w h := by
  obtain ⟨i,hi⟩ : ∃ i : ℤ, p=i+1 := ⟨p-1,by omega⟩
  subst p
  let u : TermsAt L (i+q+1) := fun w h => commutator (p:=i) (q:=q) a g w h
  have hu : Multilinear u := by
    intro x y z d j n v w h
    exact Lw.bracketLinear i q a g ha hg v w h
  have e : i+q+1=(i+1)+q := by omega
  have hru : Multilinear (nativeTermsRegrade31 e u) := by
    intro x y z d j n v w h
    exact nativeTermsRegrade_multilinear31 e (f:=u) hu v w h
  refine ⟨(fun w h => nativeTermsRegrade31 e u w h),@hru,?_⟩
  intro x y n w h
  have hin : @Eq (TermsAt L ((i+1)+1))
      (@nativeTermsAdd31 k _ S L ((i+1)+1) (@f) (@nativeTermsNeg31 k _ S L ((i+1)+1) (@f')))
      (@nativeTermsDiff31 k _ S L (i+1) (@a)) := by
    funext x y n w h
    exact (sub_eq_add_neg (f w h) (f' w h)).symm.trans (hh w h)
  have hz := (nativeTermsDiff_closed31 g).mp hgc
  have h0 : commutator (p:=i) (q:=q+1) a (nativeTermsDiff31 g) w
      (by omega : w.deg+(i+(q+1)+1)=n)=0 := by
    rw [hz]
    exact commutatorNativeZeroRight31 ha w (by omega)
  have hd := nativeTermsDiff_comm31 Lw a g ha hg w (by omega : w.deg+((i+q+1)+1)=n)
  rw [h0,nativeOuterTwist_zero31,add_zero] at hd
  calc
    _ = commutator (nativeTermsAdd31 f (nativeTermsNeg31 f')) g w h := by
      rw [commutatorNativeAddLeft31 hg,Lw.negLeft (i+1) q f' g hf' hg]
      exact sub_eq_add_neg _ _
    _ = commutator (nativeTermsDiff31 a) g w h := by rw [hin]
    _ = nativeTermsDiff31 u w (by omega) := hd.symm
    _ = _ := (nativeTermsDiff_regrade31 e u w h).symm

#print axioms nativeBracket_boundaryLeft31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
