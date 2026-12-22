import HigherReconstruction.DiagonalAmbientDerivativeCurvature
import HigherReconstruction.DiagonalMoritaModel
import HigherReconstruction.DiagonalWalkLow

/-! # The literal arity-one cancellation for the corrected derivative

In manuscript §2.5, proof of `cat:point`, the correction is `−∂D`.
Calculate the three faces of a one-letter Walk on the actual mixed
probe Hom spaces.  This does not assert all-word closure. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalWeights
  FormalDiagonalHessian FormalSeriesPartial DiagonalPowerBoxes

universe u v w
variable {k : Type u} [Field k]
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace Z2
variable {A : Type v} [CommRing A] [Algebra k A]
  {c : Periodic A} {U V : Probe A c} {p : ℤ}

/-- The differential defect on the actual mixed Hom complex.
The two ends of a rectangular morphism supply different corrections. -/
theorem differentiate_d (δ : Derivation k A A) (a : Ar U V p) :
    (H U V).d p (differentiate δ a) =
      twist p (op rfl a (differentiate δ (odd U))) +
        (differentiate δ ((H U V).d p a) -
          op (show 1+p=p+1 by omega) (differentiate δ (odd V)) a) := by
  have hs (x y : Ar U V (p+1)) :
      differentiate δ (x-y) = differentiate δ x - differentiate δ y :=
    (homDerivative δ U V (p+1)).map_sub x y
  have ht (x : Ar U V (p+1)) :
      differentiate δ (twist p x) = twist p (differentiate δ x) :=
    twist_map (homDerivative δ U V (p+1)) p x
  have ha (x y : Ar U V (p+1)) :
      twist p (x+y) = twist p x + twist p y := by
    unfold twist
    split <;> abel
  simp only [formula,hs,ht,differentiate_comp,ha]
  abel

end Z2

namespace Table.Walk
variable {S : Type w} {L : Table.{u,v,w} k S} {x y : S} {p : ℤ}

/-- The actual degree-one walk differential on one letter:
front sign q=p−1; inside and last each have −twist(1)=+1. -/
theorem rhs_one_degree_one (f : TermsAt L 1) (a : (L.hom x y).X p)
    (e : (cons a (.nil x)).deg+1+1=p+1) :
    rhs f (cons a (.nil x)) e =
      twist (p-1) (L.m rfl a (f (.nil x) (n:=1) rfl)) +
        (f (cons ((L.hom x y).d p a) (.nil x)) (n:=p+1)
          (by rw [deg_cons,deg_nil]; omega) +
          L.m (show 1+p=p+1 by omega) (f (.nil y) (n:=1) rfl) a) := by
  have hOdd (b : (L.hom x y).X (p+1)) : twist (1 : ℤ) b = -b := by
    unfold twist
    exact if_neg (by decide)
  rw [rhs,front_cons,scan_cons,following_nil,scan_nil,inside,finalFace,Slot]
  simp only [deg_nil,zero_add,add_zero,one_mul,append_nil,hOdd,neg_neg]
  rfl

end Table.Walk

namespace Z2
open Table (Walk)
open Table.Walk
variable {I : Type v} [DecidableEq I] {F : P k I} {S : Type w}
  (probe : S → Probe (R k I) (PointRecovery.curvature F))
  (j : I)
local notation "L" => (model (algebraMap k (R k I)) probe)

/-- A single degree-one cochain candidate, agreeing with the paper at
length 0 and 1 and zero on all longer words. The table specializes
definitionally to the actual chart geometry with probe = Subtype.val. -/
def chartCorrectedTerms : TermsAt L 1 := fun {x _ n} u h =>
  Walk.rec (motive:=fun y w => w.deg+1=n → (Table.hom L x y).X n)
    (fun e => (show (1:ℤ)=n from e) ▸ chartArityZeroCorrection j (probe x))
    (fun {y z p} a tail _ =>
      Walk.rec (motive:=fun y v => ∀ a : (Table.hom L y z).X p,
        (Walk.cons a v).deg+1=n → (Table.hom L x z).X n)
        (fun b e => by
          have he : p-1+0+1=n := e
          have hn : p=n := by omega
          exact hn ▸ differentiate (coordDeriv (R:=k) j) b)
        (fun _ _ _ _ _ => 0) tail a) u h

theorem chartCorrectedTerms_nil (x : S) :
    chartCorrectedTerms probe j (.nil x) (n:=1) rfl =
      chartArityZeroCorrection j (probe x) := rfl

theorem chartCorrectedTerms_one {x y : S} {p : ℤ} (a : (Table.hom L x y).X p)
    (e : (Walk.cons a (.nil x)).deg+1=p) :
    chartCorrectedTerms probe j (.cons a (.nil x)) e =
      differentiate (coordDeriv (R:=k) j) a := rfl

/-- Empty-word closure for this same cochain candidate. -/
theorem chartCorrected_closed_zero (h : coordDeriv (R:=k) j F = 0) (x : S) :
    (Table.hom L x x).d 1 (chartCorrectedTerms probe j (.nil x) (n:=1) rfl) =
      rhs (chartCorrectedTerms probe j) (.nil x) (n:=2) rfl := by
  rw [chartCorrectedTerms_nil,rhs_empty]
  exact chart_arity_zero_closed j (probe x) h

/-- The one-letter Hochschild closure equation, on the literal ambient
word rather than just its restriction to End(K). -/
theorem chartCorrected_closed_one {x y : S} {p : ℤ} (a : (Table.hom L x y).X p)
    (e : (Walk.cons a (.nil x)).deg+1=p) :
    (Table.hom L x y).d p (chartCorrectedTerms probe j (.cons a (.nil x)) e) =
      rhs (chartCorrectedTerms probe j) (.cons a (.nil x)) (congrArg (·+1) e) := by
  rw [rhs_one_degree_one,chartCorrectedTerms_one,chartCorrectedTerms_one,
    chartCorrectedTerms_nil,chartCorrectedTerms_nil]
  let δ := coordDeriv (R:=k) j
  change (H (probe x) (probe y)).d p (differentiate δ a) =
    twist (p-1) (op rfl a (chartArityZeroCorrection j (probe x))) +
      (differentiate δ ((H (probe x) (probe y)).d p a) +
        op (show 1+p=p+1 by omega) (chartArityZeroCorrection j (probe y)) a)
  have hs (b : Ar (probe x) (probe y) (p+1)) :
      twist (p-1) (-b) = twist p b := calc
    _ = -twist (p-1) b := by unfold twist; split <;> rfl
    _ = twist (p-1+1) b := (twist_succ _ _).symm
    _ = twist p b := congrArg (fun n => twist n b) (by omega)
  simp only [chartArityZeroCorrection,map_neg,LinearMap.neg_apply,hs]
  rw [differentiate_d,sub_eq_add_neg]

#print axioms differentiate_d
#print axioms Table.Walk.rhs_one_degree_one
#print axioms chartCorrected_closed_zero
#print axioms chartCorrected_closed_one

end Z2
end HigherReconstruction.PointRecovery.Morita
end
