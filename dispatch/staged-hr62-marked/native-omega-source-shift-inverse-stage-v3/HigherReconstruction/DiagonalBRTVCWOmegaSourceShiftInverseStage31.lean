import HigherReconstruction.DiagonalBRTVCWOmegaSourceShiftFixed31

/-! Inverse of the explicit degree+1 source reindexing on every actual
Ω row. The same (-1)^p sign is used in both directions. This is needed
for the genuine degree−1 original cone inclusion, not an abstract
replacement of the CW window. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaSourceShift31

open BoundedCoh (shiftOne31)
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move move_refl move_comp preCast pre_idx)
open GenericRaw (eps eps_zero eps_succ)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

private theorem backSourceIndex31 (i : ℤ) : (i-1)+1 = i := by omega

private theorem backOutputIndex31 (q : ℤ) (p t : ℕ) (i : ℤ) :
    idx (q+1) p t (i-1) = idx q p t i :=
  (pre_idx q p t (i-1)).symm.trans (congrArg (idx q p t) (backSourceIndex31 i))

def shiftSourceBackRows31 (B C : BoundedCoh R) (q : ℤ) (t : ℕ)
    (a : Carrier k (shiftOne31 B) C t (q+1)) : Carrier k B C t q :=
  fun p i => eps k p • (move k C t (backOutputIndex31 q p t i)).comp
    ((a p (i-1)).comp (move k B p (backSourceIndex31 i).symm))

def shiftSourceBackLinear31 (B C : BoundedCoh R) (q : ℤ) (t : ℕ) :
    Carrier k (shiftOne31 B) C t (q+1) →ₗ[k] Carrier k B C t q where
  toFun := shiftSourceBackRows31 k B C q t
  map_add' a b := by
    funext p i
    simp only [shiftSourceBackRows31, Pi.add_apply, LinearMap.add_comp, LinearMap.comp_add, smul_add]
  map_smul' c a := by
    funext p i
    simp only [shiftSourceBackRows31, Pi.smul_apply, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
    rw [mul_comm (eps k p) c]
    rfl

theorem backSource_row31 (B C : BoundedCoh R) (q : ℤ) (p t : ℕ)
    (a : Carrier k (shiftOne31 B) C t (q+1)) {i j : ℤ} (h : j+1=i) :
    shiftSourceBackRows31 k B C q t a p i =
      eps k p •
        (move k C t ((pre_idx q p t j).symm.trans (congrArg (idx q p t) h))).comp
          ((a p j).comp (move k B p h.symm)) := by
  have hj : i-1=j := by omega
  subst j
  rfl

private theorem eps_twice_smul31 {V : Type u} [AddCommGroup V] [Module k V]
    (p : ℕ) (z : V) : eps k p • (eps k p • z) = z := by
  induction p with
  | zero => simp only [eps_zero, one_smul]
  | succ p ih => simp only [eps_succ, neg_smul, smul_neg, neg_neg, ih]

private theorem directRow_transport31 (B C : BoundedCoh R) (q : ℤ) (p t : ℕ)
    (a : Carrier k B C t q) {i j : ℤ} (h : i=j) (x : stage k (B.term j) p) :
    move k C t (congrArg (idx q p t) h) (a p i (move k B p h.symm x)) = a p j x := by
  cases h
  simp only [move_refl, LinearMap.id_apply]

theorem shiftSourceBack_left31 (B C : BoundedCoh R) (q : ℤ) (t : ℕ)
    (a : Carrier k B C t q) :
    shiftSourceBackLinear31 k B C q t (shiftSourceLinear31 k B C q t a) = a := by
  funext p i
  apply LinearMap.ext
  intro x
  let h := backSourceIndex31 i
  let e := pre_idx q p t (i-1)
  change eps k p • move k C t (e.symm.trans (congrArg (idx q p t) h))
      (eps k p • move k C t e (a p ((i-1)+1) (move k B p h.symm x))) = a p i x
  rw [map_smul, eps_twice_smul31, move_comp]
  exact directRow_transport31 k B C q p t a h x

theorem shiftSourceBack_right31 (B C : BoundedCoh R) (q : ℤ) (t : ℕ)
    (a : Carrier k (shiftOne31 B) C t (q+1)) :
    shiftSourceLinear31 k B C q t (shiftSourceBackLinear31 k B C q t a) = a := by
  funext p j
  apply LinearMap.ext
  intro x
  let e := pre_idx q p t j
  change eps k p • move k C t e (shiftSourceBackRows31 k B C q t a p (j+1) x) = a p j x
  rw [backSource_row31 k B C q p t a (rfl : j+1=j+1)]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, move_refl, LinearMap.id_apply, map_smul,
    eps_twice_smul31, move_comp]
  rfl

#print axioms shiftSourceBack_left31
#print axioms shiftSourceBack_right31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaSourceShift31
end
