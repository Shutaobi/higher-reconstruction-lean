import HigherReconstruction.DiagonalWalkRawDiff31
import HigherReconstruction.DiagonalWalkClosed

/-! The genuine full restriction of all cochains along the prescribed
dg embedding. The native differential fits before passing to any
cohomology or making any density claim. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T} {A : L.Embedding M}
variable {r : ℤ} {x y : S}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 135000

theorem Fits.rawDiff31 {f : RawTerms31 L r} {g : RawTerms31 M r}
    (h : Fits A (rawCoeff31 f) (rawCoeff31 g)) :
    Fits A (rawCoeff31 (rawDiff31 L r f)) (rawCoeff31 (rawDiff31 M r g)) := by
  intro x y n a e
  have e' : (a.deg+r)+1=n := by omega
  cases e'
  have eg : (a.map A).deg+r=a.deg+r := by rw [deg_map]
  calc
    _ = A.push x y (a.deg+r+1)
        ((L.hom x y).d (a.deg+r) (rawCoeff31 f a rfl) - rhs (rawCoeff31 f) a rfl) :=
      congrArg (A.push x y (a.deg+r+1)) (rawDiff31_read a rfl f)
    _ = (M.hom (A.obj x) (A.obj y)).d (a.deg+r) (rawCoeff31 g (a.map A) eg) -
        rhs (rawCoeff31 g) (a.map A) (congrArg (·+1) eg) := by
      rw [map_sub,deriv_map,h,h.map_rhs]
    _ = _ := (rawDiff31_read (a.map A) eg g).symm

def rawPullAt31 (q : Total A) (r : ℤ) (a : Walk L x y) :
    RawTerms31 M r →ₗ[k] (L.hom x y).X (a.deg+r) :=
  (LinearEquiv.ofBijective (A.push x y (a.deg+r)) (q _ _ _)).symm.toLinearMap.comp
    (rawCoeffEval31 (a.map A) (by rw [deg_map]))

def rawPull31 (q : Total A) (r : ℤ) : RawTerms31 M r →ₗ[k] RawTerms31 L r where
  toFun f := fun _ _ a => rawPullAt31 q r a f
  map_add' f g := by
    funext x y a
    exact map_add (rawPullAt31 q r a) f g
  map_smul' c f := by
    funext x y a
    exact map_smul (rawPullAt31 q r a) c f

theorem rawPull31_fits (q : Total A) (f : RawTerms31 M r) :
    Fits A (rawCoeff31 (rawPull31 q r f)) (rawCoeff31 f) := by
  intro x y n a h
  subst n
  exact (LinearEquiv.ofBijective (A.push x y (a.deg+r)) (q _ _ _)).apply_symm_apply _

theorem rawPull31_read (q : Total A) (f : RawTerms31 M r) :
    @Eq (TermsAt L r) (@rawCoeff31 k _ S L r (rawPull31 q r f)) (fun {x y n} a h =>
      pull q (rawCoeff31 f) (x:=x) (y:=y) (n:=n) a h) := by
  funext x y n a e
  apply (q x y n).injective
  exact (rawPull31_fits q f a e).trans ((pull_fits q (rawCoeff31 f) a e).symm)

theorem rawPull31_multilinear (q : Total A) (f : RawTerms31 M r)
    (hf : Multilinear (rawCoeff31 f)) : Multilinear (rawCoeff31 (rawPull31 q r f)) :=
  Fits.linear (A:=A) (f:=rawCoeff31 (rawPull31 q r f)) (g:=rawCoeff31 f) (rawPull31_fits q f) q hf

theorem rawPull31_diff (q : Total A) (f : RawTerms31 M r) :
    rawDiff31 L r (rawPull31 q r f) = rawPull31 q (r+1) (rawDiff31 M r f) := by
  funext x y a
  apply (q x y (a.deg+(r+1))).injective
  exact (Fits.rawDiff31 (A:=A) (f:=rawPull31 q r f) (g:=f) (rawPull31_fits q f) a rfl).trans
    ((rawPull31_fits q (rawDiff31 M r f) a rfl).symm)

#print axioms Fits.rawDiff31
#print axioms rawPull31_fits
#print axioms rawPull31_read
#print axioms rawPull31_multilinear
#print axioms rawPull31_diff
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
