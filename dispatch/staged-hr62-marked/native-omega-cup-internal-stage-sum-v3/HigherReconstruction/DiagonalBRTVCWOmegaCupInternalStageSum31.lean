import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalArity31

/-! Internal Leibniz on the entire actual finite bounded CW
convolution. This part preserves arity, so each index of the
original `Fin(n+1)` sum uses the same proved literal cut. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move move_refl internalStage internalStage_apply)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupStage_internal_leibniz_apply31 (r s : ℤ) (t uₒ n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s)
    (i : ℤ) (x : stage k (A.term i) n) :
    internalStage k (r+s) (t+uₒ) (boundedCupStage31 k r s t uₒ a b) n i x =
    move k C (t+uₒ) (congrArg (fun q : ℤ => idx q n (t+uₒ) i) (cupInternalRightDegree31 r s))
      (boundedCupStage31 k r (s+1) t uₒ a (internalStage k s uₒ b) n i x) +
    exteriorSign k s •
      move k C (t+uₒ) (congrArg (fun q : ℤ => idx q n (t+uₒ) i) (cupInternalLeftDegree31 r s))
        (boundedCupStage31 k (r+1) s t uₒ (internalStage k r t a) b n i x) := by
  simp only [internalStage_apply,boundedCupStage31,LinearMap.sum_apply,map_sum,Finset.smul_sum]
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact cupCutAtArity_internal_leibniz31 k r s t uₒ n a b i j x

theorem carrier_degree_cast_apply31 {q q' : ℤ} (e : q = q') (t n : ℕ)
    (a : Carrier k A C t q) (i : ℤ) (x : stage k (A.term i) n) :
    cast (congrArg (Carrier k A C t) e) a n i x =
      move k C t (congrArg (fun d : ℤ => idx d n t i) e) (a n i x) := by
  cases e
  calc
    _ = a n i x := rfl
    _ = _ := by rw [move_refl,LinearMap.id_apply]

theorem boundedCupStage_internal_leibniz31 (r s : ℤ) (t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) :
    internalStage k (r+s) (t+uₒ) (boundedCupStage31 k r s t uₒ a b) =
    cast (congrArg (Carrier k A C (t+uₒ)) (cupInternalRightDegree31 r s))
      (boundedCupStage31 k r (s+1) t uₒ a (internalStage k s uₒ b)) +
    exteriorSign k s •
      cast (congrArg (Carrier k A C (t+uₒ)) (cupInternalLeftDegree31 r s))
        (boundedCupStage31 k (r+1) s t uₒ (internalStage k r t a) b) := by
  funext n i
  apply LinearMap.ext
  intro x
  simp only [Pi.add_apply,Pi.smul_apply,LinearMap.add_apply,LinearMap.smul_apply]
  have hr := carrier_degree_cast_apply31 k (A:=A) (C:=C) (cupInternalRightDegree31 r s)
    (t+uₒ) n (boundedCupStage31 k r (s+1) t uₒ a (internalStage k s uₒ b)) i x
  have hl := carrier_degree_cast_apply31 k (A:=A) (C:=C) (cupInternalLeftDegree31 r s)
    (t+uₒ) n (boundedCupStage31 k (r+1) s t uₒ (internalStage k r t a) b) i x
  exact (boundedCupStage_internal_leibniz_apply31 k r s t uₒ n a b i x).trans
    (congrArg₂ (· + ·) hr.symm (congrArg (fun z => exteriorSign k s • z) hl.symm))

#print axioms boundedCupStage_internal_leibniz_apply31
#print axioms carrier_degree_cast_apply31
#print axioms boundedCupStage_internal_leibniz31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
