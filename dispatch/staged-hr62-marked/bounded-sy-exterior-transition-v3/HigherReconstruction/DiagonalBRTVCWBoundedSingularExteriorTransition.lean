import HigherReconstruction.DiagonalBRTVCWBoundedSingularExterior
import HigherReconstruction.DiagonalBRTVCWBoundedMixedSquare
import HigherReconstruction.DiagonalBRTVCWOmegaPrependNaturality

/-! The actual (9.1) transition commutes with the exterior part of the
bounded Ω-stage differential. The unsigned normalized coface
anticommutes with prepend; the total transition sign cancels it. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularExteriorTransition
open BoundedCoh (castComponent)
open BoundedSingularStage (Carrier idx stageCast transition_index transitionStage)
open BoundedSingularExterior (exteriorStage exteriorCast exterior_index)
open BoundedExterior (exteriorSign)
open BoundedMixedSquare (exterior_sign_succ)
open OmegaCofaceNaturality (coface_post_stage prepend_post_stage)
open GenericTensorDescend (coface)
open GenericRaw (RowAt)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

private def move (B : BoundedCoh R) (t : ℕ) {i j : ℤ} (h : i = j) :
    stage k (B.term i) t →ₗ[k] stage k (B.term j) t :=
  atStage k (M:=B.term i) (N:=B.term j) t (castComponent B h)

private theorem move_trans (B : BoundedCoh R) (t : ℕ) {i j l : ℤ}
    (h : i = j) (h' : j = l) (x : stage k (B.term i) t) :
    move k B t h' (move k B t h x) = move k B t (h.trans h') x := by
  cases h
  cases h'
  change atStage k (M:=B.term i) (N:=B.term i) t LinearMap.id
       (atStage k (M:=B.term i) (N:=B.term i) t LinearMap.id x) =
    atStage k (M:=B.term i) (N:=B.term i) t LinearMap.id x
  simp only [atStage_id, LinearMap.id_apply]

private theorem target_cast_routes (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k (B.term (idx q p t i)) (t+1)) :
    exteriorCast k B q (p+1) (t+1) i (stageCast k B q p t i x) =
      stageCast k B (q+1) (p+1) t i
        (atStage k (M:=B.term (idx q p t i)) (N:=B.term (idx (q+1) (p+1) t i)) (t+1)
          (castComponent B (exterior_index q p t i)) x) := by
  change move k B (t+1) (exterior_index q (p+1) (t+1) i)
    (move k B (t+1) (transition_index q p t i) x) =
    move k B (t+1) (transition_index (q+1) (p+1) t i)
      (move k B (t+1) (exterior_index q p t i) x)
  simp only [move_trans]

private theorem actual_unsigned_corner (A B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (a : RowAt k (A.term i) (B.term (idx q p t i)) p t) :
    (exteriorCast k B q (p+1) (t+1) i).comp
      (coface k R (A.term i) (N:=B.term (idx q (p+1) (t+1) i)) (p+1) (t+1)
        ((stageCast k B q p t i).comp (GenericRaw.prepend k p t a))) =
      -((stageCast k B (q+1) (p+1) t i).comp
        (GenericRaw.prepend k (p+1) t ((exteriorCast k B q p t i).comp (coface k R (A.term i) p t a)))) := by
  have ha : coface k R (A.term i) (N:=B.term (idx q p t i)) (p+1) (t+1)
      (GenericRaw.prepend k p t a) = -(GenericRaw.prepend k (p+1) t (coface k R (A.term i) p t a)) :=
    LinearMap.congr_fun
      (GenericTransition.unsigned_anti k (A.term i) (N:=B.term (idx q p t i)) p t) a
  rw [show stageCast k B q p t i =
      atStage k (M:=B.term (idx q p t i)) (N:=B.term (idx q (p+1) (t+1) i)) (t+1)
        (castComponent B (transition_index q p t i)) from rfl, coface_post_stage, ha]
  rw [show exteriorCast k B q p t i =
      atStage k (M:=B.term (idx q p t i)) (N:=B.term (idx (q+1) (p+1) t i)) t
        (castComponent B (exterior_index q p t i)) from rfl, prepend_post_stage]
  simp only [LinearMap.comp_neg]
  exact congrArg Neg.neg (LinearMap.ext fun x =>
    target_cast_routes k B q p t i (GenericRaw.prepend k (p+1) t (coface k R (A.term i) p t a) x))

theorem transition_exterior_square (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    exteriorStage k (A:=A) (B:=B) q (t+1) (transitionStage k (A:=A) (B:=B) q t a) =
      transitionStage k (A:=A) (B:=B) (q+1) t (exteriorStage k (A:=A) (B:=B) q t a) := by
  funext p i
  cases p with
  | zero => rfl
  | succ p =>
    cases p with
    | zero => simp only [exteriorStage, transitionStage, map_zero, LinearMap.comp_zero, smul_zero]
    | succ p =>
      simp only [exteriorStage, transitionStage, map_smul, LinearMap.comp_smul, smul_smul,
        actual_unsigned_corner, smul_neg, exterior_sign_succ, neg_mul, neg_smul]

#print axioms transition_exterior_square
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularExteriorTransition
end
