import HigherReconstruction.DiagonalBRTVCWBoundedSingularPreLocal31

/-! The arity-p associated graded of the actual fixed-Ω Yoneda
complex. Terms, internal differential and ordinary precomposition are
read from the very same carrier. The exterior term at p uses only p−1.
No quasi-invariance is assumed or asserted here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CWArityRows31
open DiagonalTower (Cochain Chain)
open BoundedSingularStage (Carrier idx)
open BoundedSingularStageComplex (stageComplex)
open BoundedSingularInternal (internalStage internalLinear internalStage_apply internal_stage_square)
open BoundedSingularExterior (exteriorStage)
open BoundedSingularPreStage (pre preLinear pre_internal)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B T : BoundedCoh R}

abbrev OmegaRow31 (A T : BoundedCoh R) (p t : ℕ) (q : ℤ) :=
  ∀ i : ℤ, stage k (A.term i) p →ₗ[k] stage k (T.term (idx q p t i)) t

def omegaPlaceRow31 {p t : ℕ} {q : ℤ} (a : OmegaRow31 k A T p t q) : Carrier k A T t q :=
  fun l => if h : p = l then cast (congrArg (fun j => OmegaRow31 k A T j t q) h) a else 0

theorem omegaPlaceRow_same31 {p t : ℕ} {q : ℤ} (a : OmegaRow31 k A T p t q) :
    omegaPlaceRow31 k a p = a := by
  unfold omegaPlaceRow31
  rw [dif_pos (rfl : p = p)]
  rfl

theorem omegaPlaceRow_other31 {p l t : ℕ} {q : ℤ} (a : OmegaRow31 k A T p t q)
    (hp : l ≠ p) : omegaPlaceRow31 k a l = 0 := by
  simp only [omegaPlaceRow31, dif_neg (Ne.symm hp)]

def omegaRowEval31 (A T : BoundedCoh R) (p t : ℕ) (q : ℤ) :
    Carrier k A T t q →ₗ[k] OmegaRow31 k A T p t q where
  toFun a := a p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def omegaRowPlaceLinear31 (A T : BoundedCoh R) (p t : ℕ) (q : ℤ) :
    OmegaRow31 k A T p t q →ₗ[k] Carrier k A T t q where
  toFun := omegaPlaceRow31 k
  map_add' a b := by
    funext l
    by_cases h : l = p
    · subst l
      simp only [Pi.add_apply,omegaPlaceRow_same31]
    · simp only [Pi.add_apply,omegaPlaceRow_other31 k _ h,zero_add]
  map_smul' c a := by
    funext l
    by_cases h : l = p
    · subst l
      simp only [Pi.smul_apply,omegaPlaceRow_same31]
      rfl
    · simp only [Pi.smul_apply,omegaPlaceRow_other31 k _ h,smul_zero]

def omegaRowD31 (A T : BoundedCoh R) (p t : ℕ) (q : ℤ) :
    OmegaRow31 k A T p t q →ₗ[k] OmegaRow31 k A T p t (q+1) :=
  (omegaRowEval31 k A T p t (q+1)).comp
    ((internalLinear k (A:=A) (B:=T) q t).comp (omegaRowPlaceLinear31 k A T p t q))

theorem omegaRowD_read31 (p t : ℕ) (q : ℤ) (a : Carrier k A T t q) :
    omegaRowD31 k A T p t q (a p) = internalStage k (A:=A) (B:=T) q t a p := by
  funext i
  apply LinearMap.ext
  intro x
  change internalStage k (A:=A) (B:=T) q t (omegaPlaceRow31 k (a p)) p i x =
    internalStage k (A:=A) (B:=T) q t a p i x
  simp only [internalStage_apply,omegaPlaceRow_same31]

def omegaRowComplex31 (A T : BoundedCoh R) (p t : ℕ) : Cochain.{u,u} k where
  X := OmegaRow31 k A T p t
  d := omegaRowD31 k A T p t
  dd q x := by
    let a := omegaPlaceRow31 k x
    have ha : a p = x := omegaPlaceRow_same31 k x
    have hs := congrArg (fun v : Carrier k A T t ((q+1)+1) => v p)
      (internal_stage_square k (A:=A) (B:=T) q t a)
    change internalStage k (A:=A) (B:=T) (q+1) t
      (internalStage k (A:=A) (B:=T) q t a) p = 0 at hs
    rw [← omegaRowD_read31 k p t (q+1), ← omegaRowD_read31 k p t q, ha] at hs
    exact hs

def omegaRowPreMap31 (f : Chain A.cochain B.cochain) (T : BoundedCoh R) (p t : ℕ) (q : ℤ) :
    OmegaRow31 k B T p t q →ₗ[k] OmegaRow31 k A T p t q :=
  (omegaRowEval31 k A T p t q).comp
    ((preLinear k (A:=A) (B:=B) (C:=T) f q t).comp (omegaRowPlaceLinear31 k B T p t q))

theorem omegaRowPre_read31 (f : Chain A.cochain B.cochain) (p t : ℕ) (q : ℤ)
    (a : Carrier k B T t q) :
    omegaRowPreMap31 k f T p t q (a p) = pre k (A:=A) (B:=B) (C:=T) f q t a p := by
  funext i
  change ((omegaPlaceRow31 k (a p)) p i).comp _ = (a p i).comp _
  rw [omegaPlaceRow_same31]

def omegaRowPreChain31 (f : Chain A.cochain B.cochain) (T : BoundedCoh R) (p t : ℕ) :
    Chain (omegaRowComplex31 k B T p t) (omegaRowComplex31 k A T p t) where
  app q := omegaRowPreMap31 k f T p t q
  comm q x := by
    let a := omegaPlaceRow31 k x
    have ha : a p = x := omegaPlaceRow_same31 k x
    change omegaRowD31 k A T p t q (omegaRowPreMap31 k f T p t q x) =
      omegaRowPreMap31 k f T p t (q+1) (omegaRowD31 k B T p t q x)
    rw [← ha]
    simp only [omegaRowPre_read31,omegaRowD_read31]
    exact congrArg (fun v : Carrier k A T t (q+1) => v p)
      (pre_internal k (A:=A) (B:=B) (C:=T) f q t a)

theorem omegaStageD_read_of_lower31 (p t : ℕ) (q : ℤ) (a : Carrier k A T t q)
    (h : ∀ l < p, a l = 0) :
    ((stageComplex k A T t).d q a) p = (omegaRowComplex31 k A T p t).d q (a p) := by
  change internalStage k (A:=A) (B:=T) q t a p + exteriorStage k (A:=A) (B:=T) q t a p =
    omegaRowD31 k A T p t q (a p)
  rw [omegaRowD_read31]
  have hz : exteriorStage k (A:=A) (B:=T) q t a p = 0 := by
    funext i
    cases p with
    | zero => rfl
    | succ l =>
      have he := congrFun (h l (Nat.lt_succ_self l)) i
      simp only [exteriorStage,he,Pi.zero_apply,map_zero,LinearMap.comp_zero,smul_zero]
  rw [hz, add_zero]

#print axioms omegaRowComplex31
#print axioms omegaRowPreChain31
#print axioms omegaStageD_read_of_lower31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CWArityRows31
end
