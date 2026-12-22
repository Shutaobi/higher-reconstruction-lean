import HigherReconstruction.DiagonalBRTVCWBoundedSingularStage
import HigherReconstruction.DiagonalBRTVCWBoundedOmegaDifferential
import HigherReconstruction.DiagonalBRTVCWBoundedInternalSquare

/-! The actual internal differential of Y(A, Ω_nc^t B). It uses the
signed differential of the genuine Ω-stage, and the original tensor
source with the Chen--Wang sign (-1)^(q+p). The square here preserves
arity. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularInternal
open BoundedCoh (target_eq castComponent)
open BoundedSingularStage (Carrier idx displaced_eq)
open BoundedSourceTensor (sourceD sourceD_sq)
open BoundedOmegaDifferential (omegaD omegaD_square)
open BoundedInternal (internalSign)
open BoundedInternalSquare (sign_succ)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

theorem post_idx (q : ℤ) (p t : ℕ) (i : ℤ) : idx q p t i + 1 = idx (q+1) p t i := by
  simp only [idx, target_eq, displaced_eq]
  omega

theorem pre_idx (q : ℤ) (p t : ℕ) (i : ℤ) : idx q p t (i+1) = idx (q+1) p t i := by
  simp only [idx, target_eq, displaced_eq]
  omega

def move (B : BoundedCoh R) (t : ℕ) {i j : ℤ} (h : i = j) :
    stage k (B.term i) t →ₗ[k] stage k (B.term j) t :=
  atStage k (M:=B.term i) (N:=B.term j) t (castComponent B h)

theorem move_refl (B : BoundedCoh R) (t : ℕ) (i : ℤ) :
    move k B t (rfl : i = i) = LinearMap.id := atStage_id k (M:=B.term i) t

theorem move_comp (B : BoundedCoh R) (t : ℕ) {i j l : ℤ}
    (h : i = j) (h' : j = l) (x : stage k (B.term i) t) :
    move k B t h' (move k B t h x) = move k B t (h.trans h') x := by
  cases h
  cases h'
  simp only [move_refl, LinearMap.id_apply]

theorem omegaD_move (B : BoundedCoh R) (t : ℕ) {i j : ℤ}
    (h : i = j) (x : stage k (B.term i) t) :
    omegaD k B t j (move k B t h x) =
      move k B t (congrArg (fun n : ℤ => n+1) h) (omegaD k B t i x) := by
  cases h
  simp only [move_refl, LinearMap.id_apply]

def postD (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ) :
    stage k (B.term (idx q p t i)) t →ₗ[k] stage k (B.term (idx (q+1) p t i)) t :=
  (move k B t (post_idx q p t i)).comp (omegaD k B t (idx q p t i))

def preCast (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ) :
    stage k (B.term (idx q p t (i+1))) t →ₗ[k] stage k (B.term (idx (q+1) p t i)) t :=
  move k B t (pre_idx q p t i)

def internalStage (q : ℤ) (t : ℕ) (a : Carrier k A B t q) : Carrier k A B t (q+1) := fun p i =>
  (postD k B q p t i).comp (a p i) -
    internalSign k q p • (preCast k B q p t i).comp ((a p (i+1)).comp (sourceD k A p i))

theorem internalStage_apply (q : ℤ) (t : ℕ) (a : Carrier k A B t q) (p : ℕ) (i : ℤ)
    (x : stage k (A.term i) p) :
    internalStage k (A:=A) (B:=B) q t a p i x =
      postD k B q p t i (a p i x) -
        internalSign k q p • preCast k B q p t i (a p (i+1) (sourceD k A p i x)) := rfl

def internalLinear (q : ℤ) (t : ℕ) : Carrier k A B t q →ₗ[k] Carrier k A B t (q+1) where
  toFun := internalStage k q t
  map_add' a b := by
    funext p i
    apply LinearMap.ext
    intro x
    simp only [internalStage_apply, Pi.add_apply, LinearMap.add_apply, map_add, smul_add]
    abel
  map_smul' c a := by
    funext p i
    apply LinearMap.ext
    intro x
    simp only [internalStage_apply, Pi.smul_apply, LinearMap.smul_apply, map_smul, smul_sub, smul_smul]
    rw [mul_comm (internalSign k q p) c]
    rfl

private theorem postD_first (B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ) :
    postD k B q p 0 i = BoundedInternal.postD k B q p i := by
  have hd : omegaD k B 0 (idx q p 0 i) = sourceD k B 0 (idx q p 0 i) := by
    simp only [omegaD, GenericRaw.eps_zero, one_smul]
  calc
    _ = (move k B 0 (post_idx q p 0 i)).comp (sourceD k B 0 (idx q p 0 i)) :=
      congrArg (fun F => (move k B 0 (post_idx q p 0 i)).comp F) hd
    _ = _ := LinearMap.ext fun _ => rfl

theorem internal_first (q : ℤ) (a : BoundedTheta.Carrier k A B q) :
    internalStage k (A:=A) (B:=B) q 0 a = BoundedInternal.internal k (A:=A) (B:=B) q a := by
  funext p i
  rw [internalStage, BoundedInternal.internal, postD_first]
  rfl

private theorem post_square (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k (B.term (idx q p t i)) t) :
    postD k B (q+1) p t i (postD k B q p t i x) = 0 := by
  simp only [postD, LinearMap.comp_apply, omegaD_move, omegaD_square, map_zero]

private theorem post_pre_same (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k (B.term (idx q p t (i+1))) t) :
    postD k B (q+1) p t i (preCast k B q p t i x) =
      preCast k B (q+1) p t i (postD k B q p t (i+1) x) := by
  simp only [postD, preCast, LinearMap.comp_apply, omegaD_move, move_comp]

theorem internal_stage_square (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    internalStage k (A:=A) (B:=B) (q+1) t (internalStage k (A:=A) (B:=B) q t a) = 0 := by
  funext p i
  apply LinearMap.ext
  intro x
  simp only [internalStage_apply, map_sub, map_smul, post_square, post_pre_same, sourceD_sq,
    map_zero, smul_zero, sub_zero, zero_sub, sign_succ, neg_smul, sub_self,
    Pi.zero_apply, LinearMap.zero_apply]

#print axioms internalLinear
#print axioms internal_first
#print axioms internal_stage_square
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularInternal
end
