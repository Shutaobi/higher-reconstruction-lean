import HigherReconstruction.DiagonalWalkNativeHochShape31
import HigherReconstruction.DiagonalWalkNativeStructureInnerSigned31
import HigherReconstruction.DiagonalWalkRawLinearFaces31

/-! Parity of the unsuspended internal degree of an original
Hochschild coefficient. Unlike a pure cochain-degree sign, this
normalization fixes the actual arity-zero marked unit. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable {x y z d : S} {r p n : ℤ}
set_option maxHeartbeats 1440000
set_option synthInstance.maxHeartbeats 151000

def nativeHochWalkLength31 (w : Walk L x y) : ℕ := nativeHochLength31 (nativeHochShapeOf31 w)

theorem nativeHochWalkLength_nil31 (x : S) : nativeHochWalkLength31 (nil (L:=L) x)=0 := rfl

theorem nativeHochWalkLength_cons31 (a : (L.hom y z).X p) (u : Walk L x y) :
    nativeHochWalkLength31 (cons a u)=nativeHochWalkLength31 u+1 := rfl

theorem nativeHochWalkLength_append31 (v : Walk L y z) (u : Walk L x y) :
    nativeHochWalkLength31 (v.append u)=nativeHochWalkLength31 v+nativeHochWalkLength31 u := by
  induction v with
  | nil => rw [append_nil,nativeHochWalkLength_nil31,zero_add]
  | cons a v ih =>
      rw [append_cons,nativeHochWalkLength_cons31,nativeHochWalkLength_cons31,ih]
      omega

theorem nativeHochWalkLength_map31 (A : L.Embedding M) (w : Walk L x y) :
    nativeHochWalkLength31 (w.map A)=nativeHochWalkLength31 w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (·+1) ih

def nativeHochArityGauge31 (f : TermsAt L r) : TermsAt L r :=
  fun w h => twist (r-(nativeHochWalkLength31 w : ℤ)) (f w h)

theorem nativeHochArityGauge_nilZero31 (f : TermsAt L 0) (x : S) (h : (nil (L:=L) x).deg+0=n) :
    nativeHochArityGauge31 f (.nil x) h=f (.nil x) h := rfl

theorem nativeHochArityGauge_involutive31 (f : TermsAt L r) (w : Walk L x y) (h : w.deg+r=n) :
    nativeHochArityGauge31 (nativeHochArityGauge31 f) w h=f w h := by
  let j := r-(nativeHochWalkLength31 w : ℤ)
  change twist j (twist j (f w h))=f w h
  have H : (j+j)%2=0 := by omega
  rw [nativeTwist_comp31,twist,if_pos H]

theorem nativeHochArityGauge_fits31 {A : L.Embedding M} {f : TermsAt L r} {g : TermsAt M r}
    (hfg : Fits A f g) : Fits A (nativeHochArityGauge31 f) (nativeHochArityGauge31 g) := by
  intro x y n w h
  have hw : (w.map A).deg+r=n := by
    rw [deg_map]
    exact h
  change A.push x y n (twist (r-(nativeHochWalkLength31 w : ℤ)) (f w h)) =
    twist (r-(nativeHochWalkLength31 (w.map A) : ℤ)) (g (w.map A) hw)
  rw [twist_map,nativeHochWalkLength_map31,hfg w h]

theorem nativeHochArityGauge_multilinear31 {f : TermsAt L r} (hf : Multilinear f) :
    Multilinear (nativeHochArityGauge31 f) := by
  intro x y z d p n v u h
  obtain ⟨U,hU⟩ := hf (p:=p) (n:=n) v u h
  let j := r-((nativeHochWalkLength31 v+(nativeHochWalkLength31 u+1) : ℕ) : ℤ)
  let T := rawTwistLM31 (k:=k) ((L.hom x z).X n) j
  refine ⟨T.comp U,?_⟩
  intro a
  have hl : nativeHochWalkLength31 (v.append (.cons a u))=
      nativeHochWalkLength31 v+(nativeHochWalkLength31 u+1) := by
    rw [nativeHochWalkLength_append31,nativeHochWalkLength_cons31]
  change twist (r-(nativeHochWalkLength31 (v.append (.cons a u)) : ℤ)) (Slot f v u h a)=T (U a)
  rw [hl,hU]
  exact (rawTwistLM31_apply (k:=k) _ j (U a)).symm

#print axioms nativeHochWalkLength_append31
#print axioms nativeHochWalkLength_map31
#print axioms nativeHochArityGauge_nilZero31
#print axioms nativeHochArityGauge_involutive31
#print axioms nativeHochArityGauge_fits31
#print axioms nativeHochArityGauge_multilinear31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
