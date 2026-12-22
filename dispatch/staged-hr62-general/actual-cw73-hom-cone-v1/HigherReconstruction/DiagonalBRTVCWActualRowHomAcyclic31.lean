import HigherReconstruction.DiagonalBRTVCWBoundedSingularInternal
import HigherReconstruction.DiagonalFieldAcyclicContract31

/-! At one arity the original Yoneda internal d is the graded Hom
commutator. With a k-linear contractible source, every cycle in this
literal target row is a boundary. The coefficient is the actual
internalSign k (q+1) p, not a changed convention. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CWArityRows31
open DiagonalTower (Cochain)
open DiagonalEnriched (Acyclic fieldAcyclicContract31 fieldAcyclicContract31_app)
open BoundedSingularStage (idx)
open BoundedSingularInternal (postD preCast pre_idx move move_comp move_refl omegaD_move)
open BoundedInternal (internalSign internalSign_exact)
open BoundedInternalSquare (sign_succ)
universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

abbrev CWRowHom31 (X : Cochain.{u,u} k) (T : BoundedCoh R) (p t : ℕ) (q : ℤ) :=
  ∀ i : ℤ, X.X i →ₗ[k] stage k (T.term (idx q p t i)) t

def cwRowHomD31 {X : Cochain.{u,u} k} {T : BoundedCoh R} (p t : ℕ) (q : ℤ)
    (a : CWRowHom31 k X T p t q) : CWRowHom31 k X T p t (q+1) :=
  fun i => (postD k T q p t i).comp (a i) -
    internalSign k q p • (preCast k T q p t i).comp ((a (i+1)).comp (X.d i))

theorem cwRowHomD_apply31 {X : Cochain.{u,u} k} {T : BoundedCoh R} (p t : ℕ) (q : ℤ)
    (a : CWRowHom31 k X T p t q) (i : ℤ) (x : X.X i) :
    cwRowHomD31 k p t q a i x = postD k T q p t i (a i x) -
      internalSign k q p • preCast k T q p t i (a (i+1) (X.d i x)) := rfl

def cwFromSuccessor31 {Z : ℤ → Type v} (a : ∀ i : ℤ, Z (i+1)) (i : ℤ) : Z i :=
  cast (congrArg Z (show (i-1)+1=i by omega)) (a (i-1))

theorem cwFromSuccessor_apply31 {Z : ℤ → Type v} (a : ∀ i : ℤ, Z (i+1)) (i : ℤ) :
    cwFromSuccessor31 a (i+1) = a i := by
  unfold cwFromSuccessor31
  suffices aux : ∀ j : ℤ, ∀ e : j+1=i+1, cast (congrArg Z e) (a j) = a i from
    aux ((i+1)-1) (by omega)
  intro j e
  have h : j=i := add_right_cancel e
  subst j
  rfl

private theorem postD_move_back31 (T : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k (T.term (idx (q+1) p t i)) t) :
    postD k T q p t (i+1) (move k T t (pre_idx q p t i).symm x) =
      move k T t (pre_idx (q+1) p t i).symm (postD k T (q+1) p t i x) := by
  simp only [postD,LinearMap.comp_apply,omegaD_move,move_comp]

private theorem preCast_move_cancel31 (T : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k (T.term (idx (q+1) p t i)) t) :
    preCast k T q p t i (move k T t (pre_idx q p t i).symm x) = x := by
  rw [preCast,move_comp]
  exact LinearMap.congr_fun (move_refl k T t _) x

private theorem move_preCast_cancel31 (T : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k (T.term (idx q p t (i+1))) t) :
    move k T t (pre_idx q p t i).symm (preCast k T q p t i x) = x := by
  rw [preCast,move_comp]
  exact LinearMap.congr_fun (move_refl k T t _) x

theorem cwInternalSignSq31 (q : ℤ) (p : ℕ) : internalSign k q p * internalSign k q p = 1 := by
  by_cases e : (q+(p:ℤ)) % 2 = 0
  · simp only [internalSign_exact,e,if_pos,one_mul]
  · simp only [internalSign_exact,e,if_neg,neg_mul_neg,one_mul]

theorem cwInternalSignMulNext31 (q : ℤ) (p : ℕ) :
    internalSign k q p * internalSign k (q+1) p = -1 := by
  rw [sign_succ,mul_neg,cwInternalSignSq31]

def cwRowHomPrimitive31 {X : Cochain.{u,u} k} {T : BoundedCoh R} (p t : ℕ) (q : ℤ)
    (a : CWRowHom31 k X T p t (q+1)) : CWRowHom31 k X T p t q :=
  cwFromSuccessor31 (Z:=fun i => X.X i →ₗ[k] stage k (T.term (idx q p t i)) t)
    (fun i => internalSign k (q+1) p • (move k T t (pre_idx q p t i).symm).comp
        ((a i).comp (fieldAcyclicContract31 X i)))

theorem cwRowHomPrimitive_apply31 {X : Cochain.{u,u} k} {T : BoundedCoh R}
    (p t : ℕ) (q : ℤ) (a : CWRowHom31 k X T p t (q+1)) (i : ℤ) (x : X.X (i+1)) :
    cwRowHomPrimitive31 k p t q a (i+1) x =
      internalSign k (q+1) p • move k T t (pre_idx q p t i).symm
        (a i (fieldAcyclicContract31 X i x)) := by
  unfold cwRowHomPrimitive31
  rw [cwFromSuccessor_apply31]
  rfl

theorem cwRowHomPrimitive_d31 {X : Cochain.{u,u} k} {T : BoundedCoh R}
    (hX : Acyclic X) (p t : ℕ) (q : ℤ) (a : CWRowHom31 k X T p t (q+1))
    (ha : cwRowHomD31 k p t (q+1) a = 0) : cwRowHomD31 k p t q (cwRowHomPrimitive31 k p t q a) = a := by
  have closed (i : ℤ) (x : X.X i) : postD k T (q+1) p t i (a i x) =
      internalSign k (q+1) p • preCast k T (q+1) p t i (a (i+1) (X.d i x)) := by
    have h := LinearMap.congr_fun (congrFun ha i) x
    change cwRowHomD31 k p t (q+1) a i x = 0 at h
    rw [cwRowHomD_apply31] at h
    exact sub_eq_zero.mp h
  funext j
  apply LinearMap.ext
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, j=i+1 := ⟨j-1,by omega⟩
  intro x
  rw [cwRowHomD_apply31]
  have h₁ : postD k T q p t (i+1) (cwRowHomPrimitive31 k p t q a (i+1) x) =
      a (i+1) (X.d i (fieldAcyclicContract31 X i x)) := by
    rw [cwRowHomPrimitive_apply31,map_smul,postD_move_back31,closed,map_smul,
      move_preCast_cancel31,smul_smul,cwInternalSignSq31,one_smul]
  have h₂ : internalSign k q p • preCast k T q p t (i+1)
      (cwRowHomPrimitive31 k p t q a (i+1+1) (X.d (i+1) x)) =
      -a (i+1) (fieldAcyclicContract31 X (i+1) (X.d (i+1) x)) := by
    rw [cwRowHomPrimitive_apply31,map_smul,preCast_move_cancel31,smul_smul,
      cwInternalSignMulNext31,neg_one_smul]
  rw [h₁,h₂,sub_neg_eq_add,← map_add,fieldAcyclicContract31_app X hX]

#print axioms cwRowHomPrimitive_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CWArityRows31
end
