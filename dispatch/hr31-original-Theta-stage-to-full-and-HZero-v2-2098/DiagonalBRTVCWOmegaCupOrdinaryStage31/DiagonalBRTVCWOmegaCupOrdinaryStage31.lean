import HigherReconstruction.DiagonalBRTVCWOmegaCupOrdinaryStageUnique31
import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalStageSum31
import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorBoundedCut31
import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocPrefixLength31

/-! The entire true bounded normalized cup reads the original
ordinary pre/post chain maps. Both degree and Ω-length casts are
the literal arithmetic casts of the same carriers. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open DiagonalTower (Chain)
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move move_comp move_refl)
open BoundedTheta (thetaChain)
open BoundedSingularPostStage (postStage31)
open BoundedSingularPreStage (pre)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupStage_postTheta31 (r : ℤ) (t : ℕ)
    (a : Carrier k A B t r) (f : Chain B.cochain C.cochain) :
    cast (congrArg (Carrier k A C t) (add_zero r))
      (boundedCupStage31 k r 0 t 0 a (thetaChain k (A:=B) (B:=C) f)) =
      postStage31 k (A:=A) (B:=B) (C:=C) f r t a := by
  funext n i
  apply LinearMap.ext
  intro x
  have h := carrier_degree_cast_apply31 k (A:=A) (C:=C) (add_zero r) t n
    (boundedCupStage31 k r 0 t 0 a (thetaChain k (A:=B) (B:=C) f)) i x
  rw [boundedCupStage_postTheta_unique31 k r t n a f i] at h
  exact h.trans (boundedCupCut_postTheta31 k r n t a f i x)

private theorem ordinaryCarrierRebase_apply31 {q q' : ℤ} {t t' : ℕ} (eq : q=q') (et : t=t')
    (f : Carrier k A C t q) (n : ℕ) (i : ℤ) (x : stage k (A.term i) n) :
    cupStageRebase31 k q' et (cast (congrArg (Carrier k A C t) eq) f) n i x =
      arityCast31 k (C.term (idx q' n t' i)) et
        (move k C t ((congrArg (fun q : ℤ => idx q n t i) eq).trans
          (congrArg (fun t : ℕ => idx q' n t i) et)) (f n i x)) := by
  cases eq
  cases et
  calc
    _ = f n i x := rfl
    _ = _ := by simp only [arityCast_self_apply31,move_refl,LinearMap.id_apply]

theorem boundedCupStage_preTheta31 (s : ℤ) (t : ℕ)
    (f : Chain A.cochain B.cochain) (b : Carrier k B C t s) :
    cupStageRebase31 k s (Nat.zero_add t)
      (cast (congrArg (Carrier k A C (0+t)) (zero_add s))
        (boundedCupStage31 k 0 s 0 t (thetaChain k (A:=A) (B:=B) f) b)) =
      pre k (A:=A) (B:=B) (C:=C) f s t b := by
  funext n i
  apply LinearMap.ext
  intro x
  let eₙ := Nat.zero_add n
  let eₜ := Nat.zero_add t
  let z := boundedCupCut31 k 0 s 0 t 0 n (thetaChain k (A:=A) (B:=B) f) b i
  let h₀ := congrArg (fun a : ℕ => idx (0+s) a (0+t) i) eₙ
  let h₁ := (congrArg (fun q : ℤ => idx q n (0+t) i) (zero_add s)).trans
    (congrArg (fun w : ℕ => idx s n w i) eₜ)
  have hz : cupRowRebaseBoth31 k (0+s) i eₙ (rfl : 0+t=0+t) z x =
      move k C (0+t) h₀ (z (arityCast31 k (A.term i) eₙ.symm x)) :=
    cut_arity_degree_cast_apply31 k (rfl : (0+s)=(0+s)) eₙ (0+t) i z x
  rw [ordinaryCarrierRebase_apply31 k (A:=A) (C:=C) (zero_add s) eₜ
    (boundedCupStage31 k 0 s 0 t (thetaChain k (A:=A) (B:=B) f) b) n i x,
    boundedCupStage_preTheta_unique31 k s t n f b i]
  change arityCast31 k (C.term (idx s n t i)) eₜ
    (move k C (0+t) h₁ (cupRowRebaseBoth31 k (0+s) i eₙ (rfl : 0+t=0+t) z x)) = _
  rw [hz,move_comp k C (0+t) h₀ h₁]
  exact boundedCupCut_preTheta31 k s n t f b i x

#print axioms boundedCupStage_postTheta31
#print axioms boundedCupStage_preTheta31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
