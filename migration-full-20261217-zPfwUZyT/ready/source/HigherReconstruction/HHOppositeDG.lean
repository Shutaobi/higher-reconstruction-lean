import HigherReconstruction.HHOppositeModel
import HigherReconstruction.HHBarFree

/-!
# Realizing the graded opposite by an actual DGSide

Use the ordinary opposite ring as a coordinate space, NOT as the
untwisted opposite dg algebra.  Multiplication on homogeneous elements
of unsuspended degrees i,j reverses with (-1)^(i*j). The quadratic
change of coordinates q(i)=i(i-1)/2 transports exactly this twisted
multiplication to the ordinary opposite ring. The differential is
transported as well, and the quotient map in degree zero is unchanged.
-/
namespace HigherReconstruction.HHArityCone.Opposite
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap MulOpposite
noncomputable section
variable {k A R Q : Type*} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]

def quad (i : ℤ) := i*(i-1)/2
theorem quad_twice (i : ℤ) : 2 * quad i = i*(i-1) := by
  have even : i*(i-1)%2 = 0 := by
    rw [Int.mul_emod]
    by_cases h : i%2 = 0
    · simp [h]
    · have e : (i-1)%2 = 0 := by omega
      simp [e]
  unfold quad
  omega

theorem quad_add (i j : ℤ) : quad (i+j) = quad i + quad j + i*j := by
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  rw [quad_twice,mul_add,mul_add,quad_twice,quad_twice]
  ring

def chi (g : A → ℤ) (a : A) := quad (g a + 1)

theorem twist_letter (g : A → ℤ) (a : A) :
    parityLetter (chi g) (Finsupp.single a (1:k)) =
      koszulSign k (quad (g a+1)) • Finsupp.single a 1 :=
  parityLetter_grade (chi g) (quad (g a + 1)) _ fun b hb => by
    obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a (1:k)).mp hb
    rfl

theorem twist_twice (g : A → ℤ) :
    Function.Involutive (parityLetter (k:=k) (chi g)) := by
  have h : (parityLetter (k:=k) (chi g)).comp (parityLetter (chi g)) = LinearMap.id := by
    apply ext_letter
    intro a
    rw [LinearMap.comp_apply,twist_letter,map_smul,twist_letter,
      sign_smul_involutive,LinearMap.id_apply]
  exact fun x => LinearMap.congr_fun h x

def twistEquiv (k : Type*) [Field k] (g : A → ℤ) : Letters k A ≃ₗ[k] Letters k A :=
  LinearEquiv.ofInvolutive (parityLetter (chi g)) (twist_twice g)

theorem sign_pair (g : A → ℤ) (a b : A) :
    sign k g [a,b] = koszulSign k (g a * g b) := by
  have h : exponent g [a,b] = g a * g b + 2*1 := by
    simp only [exponent, degree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  rw [sign,h,sign_even]

variable {M : Model k A R} (P : DGSide M Q)

theorem op_binary (a b : A) :
    P.unsuspend ((model M).m [a,b]) = koszulSign k (M.g a) •
      (koszulSign k ((M.g a+1)*(M.g b+1)) •
        (P.unsuspend (Finsupp.single b 1) * P.unsuspend (Finsupp.single a 1))) := by
  change P.unsuspend (opOps M.g M.m [a,b]) = _
  rw [opOps,map_neg,map_smul,show [a,b].reverse=[b,a] from rfl,P.binary,sign_pair,
    smul_smul,smul_smul,←neg_smul,←koszulSign_add,←koszulSign_add,neg_sign,
    show M.g a + (M.g a+1)*(M.g b+1) = M.g a*M.g b + M.g b + 1 + 2*M.g a by ring,sign_even]

theorem model_d₁ (M : Model k A R) : (model M).d₁ = M.d₁ := by
  apply ext_letter
  intro a
  rw [Model.d₁, Model.d₁, unary_single, unary_single]
  exact op_unary _ _ _

def opUnsuspend : Letters k A ≃ₗ[k] Qᵐᵒᵖ :=
  (twistEquiv k M.g).trans (P.unsuspend.trans (opLinearEquiv k))

theorem opUnsuspend_weight (x : Letters k A) (i : ℤ)
    (h : ∀ a ∈ x.support, M.g a + 1 = i) :
    opUnsuspend P x = koszulSign k (quad i) • op (P.unsuspend x) := by
  change op (P.unsuspend (parityLetter (chi M.g) x)) = _
  rw [parityLetter_grade (chi M.g) (quad i) x
    (fun a ha => congrArg quad (h a ha)), map_smul, op_smul]

theorem opUnsuspend_single (a : A) :
    opUnsuspend P (Finsupp.single a 1) =
      koszulSign k (quad (M.g a+1)) • op (P.unsuspend (Finsupp.single a 1)) :=
  opUnsuspend_weight P _ _ fun b hb => by
    obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a (1:k)).mp hb
    rfl

theorem opUnsuspend_proj (x : Letters k A) :
    AlgHom.op P.π (opUnsuspend P x) = (model M).proj x := by
  have h : (AlgHom.op P.π).toLinearMap.comp (opUnsuspend P).toLinearMap =
      (model M).proj := by
    apply ext_letter
    intro a
    change AlgHom.op P.π (opUnsuspend P (Finsupp.single a 1)) = _
    rw [opUnsuspend_single,map_smul,op_proj]
    change _ • op (P.π (P.unsuspend _)) = _
    rw [P.proj]
    by_cases h : M.g a = -1
    · rw [h,neg_add_cancel,show quad 0 = 0 from rfl,sign_zero,one_smul]
    · rw [M.projGrade a h,op_zero,smul_zero]
  exact LinearMap.congr_fun h x

theorem opUnsuspend_one : opUnsuspend P (Finsupp.single M.u 1) = 1 := by
  rw [opUnsuspend_single, M.unitGrade, neg_add_cancel, show quad 0 = 0 from rfl,
    sign_zero,one_smul,P.one,op_one]

theorem opUnsuspend_binary (a b : A) :
    opUnsuspend P ((model M).m [a,b]) = koszulSign k (M.g a) •
      (opUnsuspend P (Finsupp.single a 1) * opUnsuspend P (Finsupp.single b 1)) := by
  have wt : ∀ c ∈ ((model M).m [a,b]).support, M.g c+1 = (M.g a+1)+(M.g b+1) := by
    intro c hc
    have h := (model M).grade [a,b] (by simp) c hc
    change M.g c = degree M.g [a,b] + 1 at h
    simp [degree] at h
    omega
  rw [opUnsuspend_weight P _ _ wt, op_binary, op_smul, op_smul, op_mul,
    opUnsuspend_single, opUnsuspend_single, smul_mul_assoc, mul_smul_comm]
  simp only [smul_smul, ←koszulSign_add]
  rw [quad_add, show quad (M.g a+1) + quad (M.g b+1) + (M.g a+1)*(M.g b+1) +
    (M.g a + (M.g a+1)*(M.g b+1)) =
      M.g a + (quad (M.g a+1) + quad (M.g b+1)) + 2*((M.g a+1)*(M.g b+1)) by ring,sign_even]

def oppositeSide : DGSide (model M) Qᵐᵒᵖ where
  unsuspend := opUnsuspend P
  π := AlgHom.op P.π
  proj := opUnsuspend_proj P
  one := opUnsuspend_one P
  binary := opUnsuspend_binary P
  higher := by
    intro w hw
    change opOps M.g M.m w = 0
    rw [opOps, P.higher _ (by simpa using hw), smul_zero, neg_zero]

/-- The actual graded-opposite identification of k-complexes. -/
def toOpposite : Q ≃ₗ[k] Qᵐᵒᵖ := P.unsuspend.symm.trans (opUnsuspend P)

theorem toOpposite_apply (x : Letters k A) :
    toOpposite P (P.unsuspend x) = (oppositeSide P).unsuspend x := by
  rw [toOpposite,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem toOpposite_dQ (x : Q) :
    toOpposite P (P.dQ x) = (oppositeSide P).dQ (toOpposite P x) := by
  obtain ⟨x,rfl⟩ := P.unsuspend.surjective x
  rw [P.dQ_apply, map_neg, toOpposite_apply,toOpposite_apply,DGSide.dQ_apply,model_d₁]

theorem toOpposite_proj (x : Q) : (oppositeSide P).π (toOpposite P x) = op (P.π x) := by
  obtain ⟨x,rfl⟩ := P.unsuspend.surjective x
  rw [toOpposite_apply,DGSide.proj,P.proj,op_proj]

theorem toOpposite_one : toOpposite P 1 = 1 := by
  rw [← P.one,toOpposite_apply]
  exact (oppositeSide P).one


theorem toOpposite_mul_single (a b : A) :
    toOpposite P (P.unsuspend (Finsupp.single a 1) * P.unsuspend (Finsupp.single b 1)) =
      koszulSign k ((M.g a+1)*(M.g b+1)) •
      (toOpposite P (P.unsuspend (Finsupp.single b 1)) *
        toOpposite P (P.unsuspend (Finsupp.single a 1))) := by
  have h := toOpposite_apply P ((model M).m [b,a])
  rw [op_binary, map_smul, map_smul, DGSide.binary, mul_comm (M.g b+1)] at h
  change _ = koszulSign k (M.g b) • _ at h
  have eq := congrArg (fun z => koszulSign k (M.g b) • z) h
  dsimp only at eq
  rw [sign_smul_involutive, sign_smul_involutive] at eq
  rw [toOpposite_apply,toOpposite_apply,←eq,sign_smul_involutive]

private theorem on_support {V : Type*} [AddCommGroup V] [Module k V]
    (f g : Letters k A →ₗ[k] V) (x : Letters k A)
    (h : ∀ a ∈ x.support, f (Finsupp.single a 1) = g (Finsupp.single a 1)) :
    f x = g x := by
  have e : x = x.sum fun i t => t • Finsupp.single i 1 := by
    simp only [Finsupp.smul_single', mul_one, Finsupp.sum_single]
  rw [e, map_finsuppSum, map_finsuppSum]
  apply Finsupp.sum_congr
  intro i hi
  rw [map_smul, map_smul, h i hi]

/-- On arbitrary homogeneous elements, not just on monomials. -/
theorem toOpposite_mul (x y : Letters k A) (i j : ℤ)
    (hx : ∀ a ∈ x.support, M.g a + 1 = i) (hy : ∀ b ∈ y.support, M.g b + 1 = j) :
    toOpposite P (P.unsuspend x * P.unsuspend y) = koszulSign k (i*j) •
      (toOpposite P (P.unsuspend y) * toOpposite P (P.unsuspend x)) := by
  let f := ((LinearMap.mul k Q).compl₁₂ P.unsuspend.toLinearMap
    P.unsuspend.toLinearMap).compr₂ (toOpposite P).toLinearMap
  let t := (toOpposite P).toLinearMap.comp P.unsuspend.toLinearMap
  let g := koszulSign k (i*j) • ((LinearMap.mul k Qᵐᵒᵖ).compl₁₂ t t).flip
  change f x y = g x y
  apply on_support (f.flip y) (g.flip y)
  intro a ha
  apply on_support (f (Finsupp.single a 1)) (g (Finsupp.single a 1))
  intro b hb
  have e := toOpposite_mul_single P a b
  rw [hx a ha, hy b hb] at e
  exact e

theorem odd_control (x y : Letters k A)
    (hx : ∀ a ∈ x.support, M.g a + 1 = -1) (hy : ∀ b ∈ y.support, M.g b + 1 = -1) :
    toOpposite P (P.unsuspend x * P.unsuspend y) =
      -(toOpposite P (P.unsuspend y) * toOpposite P (P.unsuspend x)) := by
  rw [toOpposite_mul P x y (-1) (-1) hx hy,neg_mul_neg,one_mul,sign_one,neg_one_smul]

end
end HigherReconstruction.HHArityCone.Opposite
