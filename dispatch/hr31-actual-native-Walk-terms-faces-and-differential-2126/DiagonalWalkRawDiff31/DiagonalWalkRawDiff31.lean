import HigherReconstruction.DiagonalWalkRawLinearFaces31

/-! The original Walk signed prefix scan assembled into the actual
coefficient-linear differential. This lives on the complete raw product;
restriction to the multilinear submodule is a distinct issue. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {r n : ℤ} {x y z : S}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 140000

def rawScanLM31 (v : Walk L y z) (a : Walk L x y) :
    v.deg+a.deg+r+1=n → RawTerms31 L r →ₗ[k] (L.hom x z).X n :=
  Walk.rec (motive:=fun y a => ∀ v : Walk L y z,
    v.deg+a.deg+r+1=n → RawTerms31 L r →ₗ[k] (L.hom x z).X n)
    (fun _ _ => 0)
    (fun b a ih v h => rawInsideLM31 v b a h + rawFollowingLM31 v b a h +
      ih (v.append (cons b (.nil _))) (by
        rw [deg_append,deg_cons,deg_nil]; rw [deg_cons] at h; omega))
    a v

theorem rawScanLM31_apply (v : Walk L y z) (a : Walk L x y) (h : v.deg+a.deg+r+1=n)
    (f : RawTerms31 L r) : rawScanLM31 v a h f = scan (rawCoeff31 f) v a h := by
  induction a with
  | nil => rfl
  | cons b a ih =>
      rw [scan_cons]
      change rawInsideLM31 v b a h f + rawFollowingLM31 v b a h f +
        rawScanLM31 (v.append (cons b (.nil _))) a (by
          rw [deg_append,deg_cons,deg_nil]; rw [deg_cons] at h; omega) f = _
      rw [rawInsideLM31_apply, rawFollowingLM31_apply, ih]

def rawRhsLM31 (a : Walk L x y) (h : a.deg+r+1=n) : RawTerms31 L r →ₗ[k] (L.hom x y).X n :=
  rawFrontLM31 a h + rawScanLM31 (.nil _) a (by rw [deg_nil,zero_add,h])

theorem rawRhsLM31_apply (a : Walk L x y) (h : a.deg+r+1=n) (f : RawTerms31 L r) :
    rawRhsLM31 a h f = rhs (rawCoeff31 f) a h := by
  unfold rawRhsLM31 rhs
  rw [LinearMap.add_apply, rawFrontLM31_apply, rawScanLM31_apply]

def rawDiffTransportLM31 (C : Cochain.{u,v} k) {i j : ℤ} (h : i=j) : C.X i →ₗ[k] C.X j := by
  subst j
  exact LinearMap.id

theorem rawDiffTransportLM31_apply (C : Cochain.{u,v} k) {i j : ℤ} (h : i=j) (a : C.X i) :
    rawDiffTransportLM31 C h a = h ▸ a := by
  subst j
  rfl

def rawDiffAt31 (a : Walk L x y) (h : a.deg+r+1=n) : RawTerms31 L r →ₗ[k] (L.hom x y).X n :=
  (rawDiffTransportLM31 (L.hom x y) h).comp
    (((L.hom x y).d (a.deg+r)).comp (rawCoeffEval31 a rfl)) - rawRhsLM31 a h

theorem rawDiffAt31_apply (a : Walk L x y) (h : a.deg+r+1=n) (f : RawTerms31 L r) :
    rawDiffAt31 a h f =
      (h ▸ (L.hom x y).d (a.deg+r) (rawCoeff31 f a rfl)) - rhs (rawCoeff31 f) a h := by
  unfold rawDiffAt31
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    rawDiffTransportLM31_apply, rawRhsLM31_apply]
  rfl

def rawDiff31 (L : Table.{u,v,w} k S) (r : ℤ) : RawTerms31 L r →ₗ[k] RawTerms31 L (r+1) where
  toFun f := fun _ _ a => rawDiffAt31 a (by omega) f
  map_add' f g := by
    funext x y a
    exact map_add (rawDiffAt31 a (by omega)) f g
  map_smul' c f := by
    funext x y a
    exact map_smul (rawDiffAt31 a (by omega)) c f

theorem rawDiff31_at (a : Walk L x y) (h : a.deg+(r+1)=n) (f : RawTerms31 L r) :
    rawCoeff31 (rawDiff31 L r f) a h = rawDiffAt31 a (show a.deg+r+1=n by omega) f := by
  subst n
  rfl

theorem rawDiff31_read (a : Walk L x y) (h : a.deg+r=n) (f : RawTerms31 L r) :
    rawCoeff31 (rawDiff31 L r f) a (show a.deg+(r+1)=n+1 by omega) =
      (L.hom x y).d n (rawCoeff31 f a h) - rhs (rawCoeff31 f) a (congrArg (·+1) h) := by
  subst n
  rw [rawDiff31_at, rawDiffAt31_apply]
  rfl

theorem rawRhs31_transport (f : TermsAt L r) (a : Walk L x y) {i j : ℤ}
    (hi : a.deg+r+1=i) (h : i=j) : (h ▸ rhs f a hi) = rhs f a (hi.trans h) := by
  subst j
  rfl

theorem rawDiff31_eq_zero_iff (f : RawTerms31 L r) :
    rawDiff31 L r f = 0 ↔ Closed (rawCoeff31 f) := by
  constructor
  · intro e x y n a h
    have hh : a.deg+(r+1)=n+1 := by omega
    have hr := rawDiff31_read a h f
    have hz : rawCoeff31 (rawDiff31 L r f) a hh = 0 := by
      change rawCoeffEval31 a hh (rawDiff31 L r f) = 0
      rw [e,map_zero]
    rw [hz] at hr
    exact sub_eq_zero.mp hr.symm
  · intro hc
    funext x y a
    change rawDiffAt31 a (by omega) f = 0
    rw [rawDiffAt31_apply, hc a rfl, rawRhs31_transport, sub_self]

#print axioms rawScanLM31_apply
#print axioms rawRhsLM31_apply
#print axioms rawDiffAt31_apply
#print axioms rawDiff31_read
#print axioms rawDiff31_eq_zero_iff
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
