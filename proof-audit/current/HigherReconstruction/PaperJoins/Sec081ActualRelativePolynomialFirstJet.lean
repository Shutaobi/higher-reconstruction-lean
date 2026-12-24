import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

/-! Native first-order polynomial jets over the coefficient ring.
The derivative is the infinitesimal coefficient of the unique
polynomial evaluation with X_j sent to X_j + εδ_{ij}, ε²=0.
Thus no new derivative port or coefficient assumption is introduced. -/
noncomputable section
namespace HigherReconstruction.RelativeJets81
open MvPolynomial
universe u v
set_option autoImplicit false
variable {σ : Type u} {R : Type v} [CommRing R] [DecidableEq σ]

def relativeJet81 (i : σ) : MvPolynomial σ R →+* TrivSqZeroExt (MvPolynomial σ R) (MvPolynomial σ R) :=
  MvPolynomial.eval₂Hom
    ((TrivSqZeroExt.inlHom (MvPolynomial σ R) (MvPolynomial σ R)).comp MvPolynomial.C)
    (fun j => (MvPolynomial.X j, if j = i then 1 else 0))

private def jetFirst81 :
    TrivSqZeroExt (MvPolynomial σ R) (MvPolynomial σ R) →+* MvPolynomial σ R where
  toFun := TrivSqZeroExt.fst
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

theorem relativeJet_fst81 (i : σ) (f : MvPolynomial σ R) :
    (relativeJet81 i f).fst = f := by
  have h : (jetFirst81 : TrivSqZeroExt (MvPolynomial σ R) (MvPolynomial σ R) →+*
      MvPolynomial σ R).comp (relativeJet81 i) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change (relativeJet81 i (MvPolynomial.C r)).fst = _
      rw [relativeJet81,MvPolynomial.eval₂Hom_C]
      rfl
    · intro j
      change (relativeJet81 i (MvPolynomial.X j : MvPolynomial σ R)).fst = _
      rw [relativeJet81,MvPolynomial.eval₂Hom_X']
      rfl
  exact DFunLike.congr_fun h f

def partial81 (i : σ) : MvPolynomial σ R →+ MvPolynomial σ R where
  toFun f := (relativeJet81 i f).snd
  map_zero' := by rw [map_zero]; rfl
  map_add' f g := by rw [map_add]; rfl

theorem partial_C (i : σ) (r : R) :
    partial81 i (MvPolynomial.C r) = 0 := by
  change (relativeJet81 i _).snd = _
  rw [relativeJet81,MvPolynomial.eval₂Hom_C]
  rfl

theorem partial_X_self (i : σ) :
    partial81 i (MvPolynomial.X i : MvPolynomial σ R) = 1 := by
  change (relativeJet81 i _).snd = _
  rw [relativeJet81,MvPolynomial.eval₂Hom_X']
  exact if_pos rfl

theorem partial_X_of_ne {i j : σ} (h : j ≠ i) :
    partial81 i (MvPolynomial.X j : MvPolynomial σ R) = 0 := by
  change (relativeJet81 i _).snd = _
  rw [relativeJet81,MvPolynomial.eval₂Hom_X']
  exact if_neg h

theorem partial_one (i : σ) :
    partial81 i (1 : MvPolynomial σ R) = 0 := by
  change (relativeJet81 i 1).snd = _
  rw [map_one]
  rfl

theorem partial_mul (i : σ) (f g : MvPolynomial σ R) :
    partial81 i (f*g) = partial81 i f * g + f * partial81 i g := by
  change (relativeJet81 i (f*g)).snd =
    (relativeJet81 i f).snd * g + f * (relativeJet81 i g).snd
  rw [map_mul, TrivSqZeroExt.snd_mul, relativeJet_fst81, relativeJet_fst81,
    op_smul_eq_smul, smul_eq_mul, smul_eq_mul]
  ring

#print axioms relativeJet_fst81
#print axioms partial_C
#print axioms partial_X_self
#print axioms partial_X_of_ne
#print axioms partial_one
#print axioms partial_mul
end HigherReconstruction.RelativeJets81
end
