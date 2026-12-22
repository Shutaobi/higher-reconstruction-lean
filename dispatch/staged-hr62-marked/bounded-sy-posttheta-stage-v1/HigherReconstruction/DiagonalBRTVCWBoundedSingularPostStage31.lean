import HigherReconstruction.DiagonalBRTVCWBoundedSingularLocalComplex31
import HigherReconstruction.DiagonalBRTVCWOmegaCofaceNaturality

/-! Actual postcomposition with an ordinary chain map on a fixed Ω stage.
The term map acts below the genuine letters. This result does not wait
on signed transitions or on arbitrary singular cup compositions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPostStage

open DiagonalTower (Chain)
open BoundedSingularStage (Carrier idx)
open BoundedSingularStageComplex (stageComplex)
open BoundedSingularInternal (move move_refl postD post_idx preCast pre_idx internalStage internalStage_apply)
open BoundedSingularExterior (exteriorCast exterior_index exteriorStage)
open BoundedOmegaDifferential (omegaD)
open GenericTensorDescend (coface)
open OmegaCofaceNaturality (coface_post_stage)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

def postTerm31 (f : Chain B.cochain C.cochain) (t : ℕ) (j : ℤ) :
    stage k (B.term j) t →ₗ[k] stage k (C.term j) t :=
  atStage k (M:=B.term j) (N:=C.term j) t (f.app j)

theorem postTerm_move31 (f : Chain B.cochain C.cochain) (t : ℕ) {i j : ℤ} (h : i = j)
    (x : stage k (B.term i) t) :
    postTerm31 k (B:=B) (C:=C) f t j (move k B t h x) =
      move k C t h (postTerm31 k (B:=B) (C:=C) f t i x) := by
  cases h
  simp only [move_refl, LinearMap.id_apply]

private theorem postTerm_omegaD31 (f : Chain B.cochain C.cochain) (t : ℕ) (i : ℤ)
    (x : stage k (B.term i) t) :
    omegaD k C t i (postTerm31 k (B:=B) (C:=C) f t i x) =
      postTerm31 k (B:=B) (C:=C) f t (i+1) (omegaD k B t i x) := by
  have h := (BoundedSourceTensor.sourceChain k (A:=B) (B:=C) t f).comm i x
  simp only [omegaD, LinearMap.smul_apply, map_smul]
  exact congrArg (fun y : stage k (C.term (i+1)) t => GenericRaw.eps k t • y) h

def postStage31 (f : Chain B.cochain C.cochain) (q : ℤ) (t : ℕ)
    (a : Carrier k A B t q) : Carrier k A C t q :=
  fun p i => (postTerm31 k (B:=B) (C:=C) f t (idx q p t i)).comp (a p i)

private theorem postD_comm31 (f : Chain B.cochain C.cochain) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k (B.term (idx q p t i)) t) :
    postD k C q p t i (postTerm31 k (B:=B) (C:=C) f t (idx q p t i) x) =
      postTerm31 k (B:=B) (C:=C) f t (idx (q+1) p t i) (postD k B q p t i x) := by
  change move k C t (post_idx q p t i)
      (omegaD k C t (idx q p t i) (postTerm31 k (B:=B) (C:=C) f t (idx q p t i) x)) =
    postTerm31 k (B:=B) (C:=C) f t (idx (q+1) p t i)
      (move k B t (post_idx q p t i) (omegaD k B t (idx q p t i) x))
  rw [postTerm_omegaD31, postTerm_move31]

private theorem preCast_comm31 (f : Chain B.cochain C.cochain) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k (B.term (idx q p t (i+1))) t) :
    preCast k C q p t i (postTerm31 k (B:=B) (C:=C) f t (idx q p t (i+1)) x) =
      postTerm31 k (B:=B) (C:=C) f t (idx (q+1) p t i) (preCast k B q p t i x) :=
  (postTerm_move31 k f t (pre_idx q p t i) x).symm

private theorem exteriorCast_comm31 (f : Chain B.cochain C.cochain)
    (q : ℤ) (p t : ℕ) (i : ℤ) (x : stage k (B.term (idx q p t i)) t) :
    exteriorCast k C q p t i (postTerm31 k (B:=B) (C:=C) f t (idx q p t i) x) =
      postTerm31 k (B:=B) (C:=C) f t (idx (q+1) (p+1) t i) (exteriorCast k B q p t i x) :=
  (postTerm_move31 k f t (exterior_index q p t i) x).symm

theorem postStage_internal31 (f : Chain B.cochain C.cochain) (q : ℤ) (t : ℕ)
    (a : Carrier k A B t q) :
    internalStage k (A:=A) (B:=C) q t (postStage31 k (A:=A) (B:=B) (C:=C) f q t a) =
      postStage31 k (A:=A) (B:=B) (C:=C) f (q+1) t (internalStage k (A:=A) (B:=B) q t a) := by
  funext p i
  apply LinearMap.ext
  intro x
  simp only [postStage31, internalStage_apply, LinearMap.comp_apply, map_sub, map_smul]
  rw [postD_comm31, preCast_comm31]

theorem postStage_exterior31 (f : Chain B.cochain C.cochain) (q : ℤ) (t : ℕ)
    (a : Carrier k A B t q) :
    exteriorStage k (A:=A) (B:=C) q t (postStage31 k (A:=A) (B:=B) (C:=C) f q t a) =
      postStage31 k (A:=A) (B:=B) (C:=C) f (q+1) t (exteriorStage k (A:=A) (B:=B) q t a) := by
  funext p i
  cases p with
  | zero => simp only [exteriorStage, postStage31, LinearMap.comp_zero]
  | succ p =>
    apply LinearMap.ext
    intro x
    simp only [exteriorStage, postStage31, LinearMap.comp_apply, LinearMap.smul_apply,
      map_smul, postTerm31, coface_post_stage]
    exact congrArg (fun z => BoundedExterior.exteriorSign k q • z)
      (exteriorCast_comm31 k f q p t i
        (coface k R (A.term i) (N:=B.term (idx q p t i)) p t (a p i) x))

def postStageLinear31 (f : Chain B.cochain C.cochain) (q : ℤ) (t : ℕ) :
    Carrier k A B t q →ₗ[k] Carrier k A C t q where
  toFun := postStage31 k (A:=A) (B:=B) (C:=C) f q t
  map_add' a b := by
    funext p i
    apply LinearMap.ext
    intro x
    exact (postTerm31 k (B:=B) (C:=C) f t (idx q p t i)).map_add (a p i x) (b p i x)
  map_smul' c a := by
    funext p i
    apply LinearMap.ext
    intro x
    exact (postTerm31 k (B:=B) (C:=C) f t (idx q p t i)).map_smul c (a p i x)

def postStageChain31 (f : Chain B.cochain C.cochain) (t : ℕ) :
    Chain (stageComplex k A B t) (stageComplex k A C t) where
  app q := postStageLinear31 k (A:=A) (B:=B) (C:=C) f q t
  comm q a := by
    change internalStage k (A:=A) (B:=C) q t (postStage31 k (A:=A) (B:=B) (C:=C) f q t a) +
      exteriorStage k (A:=A) (B:=C) q t (postStage31 k (A:=A) (B:=B) (C:=C) f q t a) =
        postStage31 k (A:=A) (B:=B) (C:=C) f (q+1) t
          (internalStage k (A:=A) (B:=B) q t a + exteriorStage k (A:=A) (B:=B) q t a)
    rw [postStage_internal31, postStage_exterior31]
    exact ((postStageLinear31 k (A:=A) (B:=B) (C:=C) f (q+1) t).map_add _ _).symm

#print axioms postTerm_move31
#print axioms postStage_internal31
#print axioms postStage_exterior31
#print axioms postStageChain31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPostStage
end
