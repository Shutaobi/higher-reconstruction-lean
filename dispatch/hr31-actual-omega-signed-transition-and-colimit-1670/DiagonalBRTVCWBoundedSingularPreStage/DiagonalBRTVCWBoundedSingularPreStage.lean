import HigherReconstruction.DiagonalBRTVCWBoundedSingularLocalComplex31
import HigherReconstruction.DiagonalBRTVCWOmegaCofaceNaturality

/-! Actual precomposition by an original native chain arrow on each
bounded Y(B,Ω_nc^t C). This uses the same source tensor as the first-Y
action, and strictly commutes with the actual signed (9.1) transition. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPreStage
open DiagonalTower (Chain)
open BoundedSingularStage (Carrier transitionStage)
open BoundedSingularStageComplex (stageComplex)
open BoundedSingularInternal (internalStage_apply internalStage)
open BoundedSingularExterior (exteriorStage)
open BoundedSourceTensor (sourceD sourceChain)
open OmegaCofaceNaturality (coface_pre_stage)
open GenericRaw (RowAt)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

/-- In (7.1) the inner factor is the actual R-linear Θ(f) in arity
and degree zero, so it precomposes below all suspended letters. -/
def pre (f : Chain A.cochain B.cochain) (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    Carrier k A C t q := fun p i =>
  (a p i).comp (atStage k (M:=A.term i) (N:=B.term i) p (f.app i))

private theorem sourceD_comm (f : Chain A.cochain B.cochain) (p : ℕ) (i : ℤ)
    (x : stage k (A.term i) p) :
    sourceD k B p i (atStage k (M:=A.term i) (N:=B.term i) p (f.app i) x) =
      atStage k (M:=A.term (i+1)) (N:=B.term (i+1)) p (f.app (i+1))
        (sourceD k A p i x) :=
  (sourceChain k (A:=A) (B:=B) p f).comm i x

theorem pre_internal (f : Chain A.cochain B.cochain) (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    internalStage k (A:=A) (B:=C) q t (pre k (A:=A) (B:=B) (C:=C) f q t a) =
      pre k (A:=A) (B:=B) (C:=C) f (q+1) t (internalStage k (A:=B) (B:=C) q t a) := by
  funext p i
  apply LinearMap.ext
  intro x
  simp only [pre, internalStage_apply, LinearMap.comp_apply]
  rw [sourceD_comm]

theorem pre_exterior (f : Chain A.cochain B.cochain) (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    exteriorStage k (A:=A) (B:=C) q t (pre k (A:=A) (B:=B) (C:=C) f q t a) =
      pre k (A:=A) (B:=B) (C:=C) f (q+1) t (exteriorStage k (A:=B) (B:=C) q t a) := by
  funext p i
  cases p with
  | zero => simp only [exteriorStage, pre, LinearMap.zero_comp]
  | succ p =>
    apply LinearMap.ext
    intro x
    simp only [exteriorStage, pre, LinearMap.comp_apply, LinearMap.smul_apply, coface_pre_stage]

def preLinear (f : Chain A.cochain B.cochain) (q : ℤ) (t : ℕ) :
    Carrier k B C t q →ₗ[k] Carrier k A C t q where
  toFun := pre k (A:=A) (B:=B) (C:=C) f q t
  map_add' _ _ := by
    funext p i
    exact LinearMap.ext fun _ => rfl
  map_smul' _ _ := by
    funext p i
    exact LinearMap.ext fun _ => rfl

def preChain (f : Chain A.cochain B.cochain) (t : ℕ) :
    Chain (stageComplex k B C t) (stageComplex k A C t) where
  app q := preLinear k (A:=A) (B:=B) (C:=C) f q t
  comm q a := by
    calc
      _ = pre k (A:=A) (B:=B) (C:=C) f (q+1) t (internalStage k q t a) +
          pre k (A:=A) (B:=B) (C:=C) f (q+1) t (exteriorStage k q t a) :=
        congrArg₂ (· + ·) (pre_internal k (A:=A) (B:=B) (C:=C) f q t a)
          (pre_exterior k (A:=A) (B:=B) (C:=C) f q t a)
      _ = _ := ((preLinear k (A:=A) (B:=B) (C:=C) f (q+1) t).map_add
          (internalStage k q t a) (exteriorStage k q t a)).symm

private theorem prepend_pre {M N T : Coh R} (p t : ℕ) (f : M.M →ₗ[R] N.M)
    (a : RowAt k N T p t) :
    GenericRaw.prepend k (M:=M) (N:=T) p t (a.comp (atStage k (M:=M) (N:=N) p f)) =
      (GenericRaw.prepend k (M:=N) (N:=T) p t a).comp (atStage k (M:=M) (N:=N) (p+1) f) :=
  LinearMap.lTensor_comp (Reduced k R) (atStage k (M:=M) (N:=N) p f) a

theorem pre_transition (f : Chain A.cochain B.cochain) (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    pre k (A:=A) (B:=B) (C:=C) f q (t+1) (transitionStage k (A:=B) (B:=C) q t a) =
      transitionStage k (A:=A) (B:=C) q t (pre k (A:=A) (B:=B) (C:=C) f q t a) := by
  funext p i
  cases p with
  | zero => simp only [pre, transitionStage, LinearMap.zero_comp]
  | succ p =>
    simp only [pre, transitionStage, prepend_pre, LinearMap.smul_comp, LinearMap.comp_assoc]

#print axioms pre_internal
#print axioms pre_exterior
#print axioms preChain
#print axioms pre_transition
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPreStage
end
