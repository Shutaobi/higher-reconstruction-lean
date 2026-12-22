import HigherReconstruction.DiagonalWalkNativeHochArityGaugeEndings31

/-! The parity normalization preserves the actual signed first brace
and its actual commutator at every arity, including arity zero. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y : S} {p q n : ℤ}
variable {f : TermsAt L (p+1)} {g : TermsAt L (q+1)}
set_option maxHeartbeats 1510000
set_option synthInstance.maxHeartbeats 155000

theorem nativeHochArityGauge_beginnings31 (hf : Multilinear f) (w : Walk L x y) :
    ∀ {z : S} (v : Walk L y z) (h : v.deg+w.deg+(p+q+1)=n),
      beginnings (nativeHochArityGauge31 f) (nativeHochArityGauge31 g) v w h =
      twist (p+q+1-((nativeHochWalkLength31 v : ℤ)+(nativeHochWalkLength31 w : ℤ)))
        (beginnings f g v w h) := by
  induction w with
  | nil =>
      intro z v h
      have e : v.deg+(nil (L:=L) x).deg+(nil (L:=L) x).deg+(p+q+1)=n := by
        simp only [deg_nil] at h ⊢
        omega
      have hE := nativeHochArityGauge_endings31 (g:=g) hf v (.nil x) (.nil x) e
      simpa only [nativeHochWalkLength_nil31,Nat.cast_zero,add_zero] using hE
  | @cons y t i a w ih =>
      intro z v h
      let v' := v.append (.cons a (.nil y))
      let s := p+q+1-((nativeHochWalkLength31 v : ℤ)+(nativeHochWalkLength31 (cons a w) : ℤ))
      let j := q*(i-1)
      have h' : v'.deg+w.deg+(p+q+1)=n := by
        dsimp only [v']
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      have h₀ : v.deg+(nil (L:=L) t).deg+(cons a w).deg+(p+q+1)=n := by rw [deg_nil,add_zero];exact h
      have hs : p+q+1-((nativeHochWalkLength31 v' : ℤ)+(nativeHochWalkLength31 w : ℤ))=s := by
        dsimp only [s,v']
        simp only [nativeHochWalkLength_append31,nativeHochWalkLength_cons31,nativeHochWalkLength_nil31,
          Nat.cast_add,Nat.cast_one,Nat.cast_zero]
        omega
      have hR := ih v' h'
      rw [hs] at hR
      have hE :
          endings (nativeHochArityGauge31 f) (nativeHochArityGauge31 g) v (.nil t) (.cons a w) h₀ =
            twist s (endings f g v (.nil t) (.cons a w) h₀) := by
        simpa only [s,nativeHochWalkLength_nil31,Nat.cast_zero,add_zero] using
          (nativeHochArityGauge_endings31 (g:=g) hf v (.cons a w) (.nil t) h₀)
      let A := endings f g v (.nil t) (.cons a w) h₀
      let B := beginnings f g v' w h'
      have comm : twist j (twist s B)=twist s (twist j B) :=
        (nativeTwist_comp31 j s B).trans
          ((congrArg (fun q' => twist q' B) (add_comm j s)).trans (nativeTwist_comp31 s j B).symm)
      calc
        _ = endings (nativeHochArityGauge31 f) (nativeHochArityGauge31 g) v (.nil t) (.cons a w) h₀+
              twist j (beginnings (nativeHochArityGauge31 f) (nativeHochArityGauge31 g) v' w h') :=
          beginnings_cons (nativeHochArityGauge31 f) (nativeHochArityGauge31 g) v a w h
        _ = twist s A+twist j (twist s B) := congrArg₂ (·+·) hE (congrArg (twist j) hR)
        _ = twist s A+twist s (twist j B) := congrArg (twist s A+·) comm
        _ = twist s (A+twist j B) := (nativeTwist_add31 s A (twist j B)).symm
        _ = _ := congrArg (twist s) (beginnings_cons f g v a w h).symm

theorem nativeHochArityGauge_brace31 (hf : Multilinear f) (w : Walk L x y) (h : w.deg+(p+q+1)=n) :
    brace (nativeHochArityGauge31 f) (nativeHochArityGauge31 g) w h =
      nativeHochArityGauge31 (brace f g) w h := by
  have h' : (nil (L:=L) y).deg+w.deg+(p+q+1)=n := by rw [deg_nil,zero_add];exact h
  change beginnings (nativeHochArityGauge31 f) (nativeHochArityGauge31 g) (.nil y) w h' =
    twist (p+q+1-(nativeHochWalkLength31 w : ℤ)) (beginnings f g (.nil y) w h')
  simpa only [nativeHochWalkLength_nil31,Nat.cast_zero,zero_add] using
    (nativeHochArityGauge_beginnings31 (g:=g) hf w (.nil y) h')

theorem nativeHochArityGauge_comm31 (hf : Multilinear f) (hg : Multilinear g)
    (w : Walk L x y) (h : w.deg+(p+q+1)=n) :
    commutator (nativeHochArityGauge31 f) (nativeHochArityGauge31 g) w h =
      nativeHochArityGauge31 (commutator f g) w h := by
  let s := p+q+1-(nativeHochWalkLength31 w : ℤ)
  let j := p*q
  let A := brace f g w h
  have h' : w.deg+(q+p+1)=n := by omega
  let B := brace g f w h'
  have hG : nativeHochArityGauge31 (brace g f) w h'=twist s B := by
    change twist (q+p+1-(nativeHochWalkLength31 w : ℤ)) B=_
    have e : q+p+1-(nativeHochWalkLength31 w : ℤ)=s := by dsimp only [s];omega
    rw [e]
  have hcomm : twist j (twist s B)=twist s (twist j B) :=
    (nativeTwist_comp31 j s B).trans
      ((congrArg (fun q' => twist q' B) (add_comm j s)).trans (nativeTwist_comp31 s j B).symm)
  calc
    _ = twist s A-twist j (twist s B) :=
      congrArg₂ (·-·) (nativeHochArityGauge_brace31 (g:=g) hf w h)
        (congrArg (twist j) ((nativeHochArityGauge_brace31 (g:=f) hg w h').trans hG))
    _ = twist s A-twist s (twist j B) := congrArg (twist s A-·) hcomm
    _ = _ := by
      change twist s A-twist s (twist j B)=twist s (A-twist j B)
      simp only [sub_eq_add_neg,nativeTwist_add31,nativeTwist_neg31]

#print axioms nativeHochArityGauge_beginnings31
#print axioms nativeHochArityGauge_brace31
#print axioms nativeHochArityGauge_comm31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
