import HigherReconstruction.OddRoofNorm
import HigherReconstruction.OddRoofTransport
import HigherReconstruction.HHBarCharBiGrade

/-! A chain homotopy on the actual Taylor arrays, not just the left edge
of the small resolution. The sign of the exponential twist is independent
of the signs defining the Hochschild differential. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Twist
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic HigherReconstruction.Characteristic.DiagonalBar
open scoped TensorProduct
variable {k A : Type*} [Field k] {g e : A → ℤ} {p : ℤ}
set_option maxHeartbeats 800000

variable {D : RawDG k g}

def epsL : Taylor.Co k A →ₗ[k] Fn k A where
  toFun := eps
  map_add' f h := by
    apply ext_word
    intro w
    rw [LinearMap.add_apply,eps_word,eps_word,eps_word,Pi.add_apply]
  map_smul' c f := by
    apply ext_word
    intro w
    rw [LinearMap.smul_apply,eps_word,eps_word,Pi.smul_apply]
    rfl

theorem eps_insert (f : Taylor.Co k A) (l r : List A) (Q : L k A) :
    eps f (word l * letter Q * word r) =
      Finsupp.linearCombination k (fun a => f (l ++ a::r)) Q := by
  rw [eps_eq (fun _ => 0) 0 f,LinearMap.comp_apply,read_insert,pack_read]

theorem put_normal {u : A} {f : Taylor.Co k A} (nf : norm u f)
    (e : A → ℤ) (Q : L k A) {w : List A} (hw : u ∈ w) : eps f (put e 1 Q (word w)) = 0 := by
  rw [put_splits,map_list_sum,List.map_map]
  apply sum_vanish
  rintro ⟨l,r⟩ hl
  simp only [Function.comp_apply,signOp_word,smul_mul_assoc,map_smul,eps_insert]
  refine smul_eq_zero_of_right _ (linear_vanish (fun a => nf _ ?_) _)
  rw [← mem_splits.mp hl,List.mem_append] at hw
  rw [List.mem_append,List.mem_cons]
  exact hw.imp_right Or.inr

namespace UnitTwist
variable (U : UnitTwist D e)

def H : Module.End k (Taylor.Co k A) where
  toFun f w := U.R (eps f (U.T (word w)))
  map_add' f h := by
    funext w
    change U.R (epsL (f+h) _) = _
    rw [map_add,LinearMap.add_apply,map_add]
    rfl
  map_smul' c f := by
    funext w
    change U.R (epsL (c • f) _) = _
    rw [map_smul,LinearMap.smul_apply,map_smul]
    rfl

theorem H_eval (f : Taylor.Co k A) (w : List A) :
    U.H f w = U.R (eps f (U.T (word w))) := rfl

theorem H_eps (f : Taylor.Co k A) : eps (U.H f) = U.R.comp ((eps f).comp U.T) := by
  apply ext_word
  intro w
  rw [eps_word]
  rfl

theorem H_normal {u : A} {f : Taylor.Co k A} (nf : norm u f) : norm u (U.H f) := by
  intro w hw
  rw [H_eval,T,put_normal nf _ _ hw,map_zero]

theorem H_grade {f : Taylor.Co k A} (gf : ArrayGraded g p f) : ArrayGraded g (p-1) (U.H f) := by
  intro w
  have h : Grade g (BarTriangular.degree g w+0+p) (eps f (U.T (word w))) := by
    rw [eps_eq g p,LinearMap.comp_apply]
    exact from_word ((pack_form gf).grade (put_grade U.degree e w))
  have j := graded_mul D U.invDegree h
  rw [show -2+(BarTriangular.degree g w+0+p)+1 = BarTriangular.degree g w+(p-1) by omega] at j
  exact j

theorem H_mem {u : A} {f : Taylor.Co k A} (hf : f ∈ nc k g u p) : U.H f ∈ nc k g u (p-1) :=
  ⟨U.H_normal hf.1,U.H_grade hf.2⟩

theorem homotopy_linear (f : Fn k A) (p : ℤ) (v : V k A) :
    boundary D (p-1) (U.R.comp (f.comp U.T)) v + U.R (boundary D p f (U.T v)) =
      f v - push id e (f (signOp e 1 v)) := by
  have h : D.b (U.T v) = U.T (D.b v) := LinearMap.congr_fun U.commutes v
  have j : koszulSign k (p-1) = -koszulSign k p := by
    rw [neg_sign,show p+1=p-1+2*1 by omega,sign_even]
  rw [boundary,boundary,sub_add_cancel,U.left_cut,U.right_cut,neg_neg,j,neg_smul,neg_smul,
    LinearMap.comp_apply,LinearMap.comp_apply,h,T,conv_put,conv_put,put_empty,conv_empty_right,
    LinearMap.comp_assoc (f:=put e 1 U.q) (g:=corestrict),put_empty,empty_map,conv_empty_left,
    map_sub,map_sub,map_neg,map_add,map_smul,map_add,map_smul,smul_add,U.scalar_slot,
    LinearMap.comp_apply,LinearMap.comp_apply,U.turn]
  simp only [LinearMap.comp_assoc]
  abel

/-- Full homotopy identity, with the actual Hochschild differential. -/
theorem homotopy {f : Taylor.Co k A} (gf : ArrayGraded g p f) (w : List A) :
    δ D (p-1) (U.H f) w + U.H (δ D p f) w =
      f w - koszulSign k (BarTriangular.degree e w) • push id e (f w) := by
  rw [← eps_word (δ _ _ _),eps_δ D U.zero (U.H_grade gf),H_eps,H_eval,
    eps_δ D U.zero gf,U.homotopy_linear,signOp_word,one_mul,map_smul,map_smul,eps_word]

#print axioms H_normal
#print axioms H_grade
#print axioms H_mem
#print axioms homotopy_linear
#print axioms homotopy
end UnitTwist
end HigherReconstruction.OddRoof.Taylor.Twist
