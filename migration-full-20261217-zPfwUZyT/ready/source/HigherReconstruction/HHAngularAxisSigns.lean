import HigherReconstruction.ContactHKRSymmetrizedAxes
import HigherReconstruction.HHAngularEdgeCompiler
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! Cattaneo--Felder math/0501540v3 Appendix A.5, p.24.
The sign on the displayed coordinate formula, the tensor crossing for
coordinate derivatives of degree -ε and the Koszul sign of (s⁻¹)^⊗n are
accounted for separately. No sign or naturality assumption on input words.
For η, the even coefficient u is absorbed into the Euler derivative. -/

def onePeriod (c : Fin n → Option I) := ∀ i j, c i = none → c j = none → i = j

theorem one_reorder (c : Fin n → Option I) (u : onePeriod c) (e : Equiv.Perm (Fin n)) :
    onePeriod (c ∘ e) := fun i j l h => e.injective (u (e i) (e j) l h)

def periodFlag : Option I → ℤ
  | none => 1
  | some _ => 0

def coord (c : Fin n → Option I) : ℤ := ∑ j, (j.val:ℤ) * axisDegree (c j)

def tensorCross (c : Fin n → Option I) (d : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, if i < j then d i * (-axisDegree (c j)) else 0

def suspend (d : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j : Fin n, if i < j then d i - 1 else 0

def later (c : Fin n → Option I) (i : Fin n) : ℤ :=
  ∑ j, if i < j then periodFlag (c j) else 0

theorem no_later {c : Fin n → Option I} (u : onePeriod c) {i : Fin n} (h : c i = none) :
    later c i = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  split
  · cases e : c j with
    | none => exact False.elim ((ne_of_lt ‹i < j›) (u i j h e))
    | some _ => rfl
  · rfl

theorem coord_sum (c : Fin n → Option I) :
    coord c = ∑ i, ∑ j, if i < j then axisDegree (c j) else 0 := by
  rw [coord,Finset.sum_comm (f:=fun i j => if i < j then axisDegree (c j) else (0:ℤ))]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter,show Finset.univ.filter (fun i => i < j) = Finset.Iio j from by
    ext; simp,Finset.sum_const,Fin.card_Iio,nsmul_eq_mul]

theorem signs (c : Fin n → Option I) (d : Fin n → ℤ) :
    coord c + tensorCross c d + suspend d =
      ∑ i, later c i * (1 - d i) := by
  rw [coord_sum,tensorCross,suspend,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,later,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j
  · cases e : c j <;> simp only [if_pos h,axisDegree,periodFlag] <;> ring
  · simp only [if_neg h,add_zero,zero_mul]

theorem pure_sign (a : Fin n → I) (d : Fin n → ℤ) :
    coord (some ∘ a) + tensorCross (some ∘ a) d + suspend d = 0 := by
  rw [signs]
  simp [later,periodFlag]

theorem sum_sign (f : Fin n → ℤ) :
    (∏ i, koszulSign k (f i)) = koszulSign k (∑ i, f i) := by
  suffices ∀ S : Finset (Fin n), (∏ i ∈ S, koszulSign k (f i)) =
      koszulSign k (∑ i ∈ S, f i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,sign_zero]
  | insert a S h ih => rw [Finset.prod_insert h,Finset.sum_insert h,ih,koszulSign_add]

theorem flipSign (a d : ℤ) : koszulSign k (a * (1 - d)) =
    if a%2 = 0 then 1 else -koszulSign k d := by
  by_cases h : a%2 = 0
  · rw [if_pos h,koszulSign,Int.mul_emod,h,zero_mul,Int.zero_emod,if_pos rfl]
  rw [if_neg h]
  have t : a%2 = 1 := by omega
  obtain r|r := Int.emod_two_eq_zero_or_one d
  · have q : (a*(1-d))%2 = 1 := by rw [Int.mul_emod,t];omega
    simp [koszulSign,q,r]
  · have q : (a*(1-d))%2 = 0 := by rw [Int.mul_emod,t];omega
    simp [koszulSign,q,r]

#print axioms coord_sum
#print axioms signs
#print axioms pure_sign
#print axioms flipSign
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! Compare the normalized matrix-lift derivative used on the
small diagonal with the literal contraction in the angular graph. -/
open HigherReconstruction.KoszulWick

theorem same_contract {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (f : V →ₗ[R] R) (x : ExteriorAlgebra R V) :
    ExteriorDiff.contract f x =
      CliffordAlgebra.contractLeft (Q:=0) f x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [ExteriorDiff.contract_scalar,Algebra.algebraMap_eq_smul_one,map_smul,
      CliffordAlgebra.contractLeft_one,smul_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | ι_mul x v ih =>
    change ExteriorDiff.contract f (ExteriorAlgebra.ι R v * x) = _
    rw [ExteriorDiff.contract_mul,ExteriorDiff.contract_ι,ih,CliffordAlgebra.involute_ι,
      CliffordAlgebra.contractLeft_ι_mul,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,
      one_mul,neg_mul]
    abel

theorem same_theta (i : I) (x : Exterior k I) :
    thetaDiff i x = D k i x := by
  let f := LinearMap.proj (R:=Periodic k) (φ:=fun _ : I => Periodic k) i
  change ExteriorDiff.contract f x = CliffordAlgebra.contractLeft (Q:=0) f x
  exact same_contract (R:=Periodic k) (V:=I → Periodic k) f x

def grade : Module.End k (Exterior k I) :=
  (KoszulWick.sign (R:=Periodic k) (V:=I → Periodic k)).toLinearMap.restrictScalars k

theorem grade_one : grade (k:=k) (I:=I) 1 = 1 := map_one KoszulWick.sign

theorem grade_axis (z : Option I) :
    grade (axis k z) = koszulSign k (axisDegree z) • axis k z := by
  cases z with
  | none =>
    change KoszulWick.sign (algebraMap (Periodic k) _ (period k 1)) = _
    rw [AlgHom.commutes,axisDegree,axis,show koszulSign k 2 = 1 from rfl,one_smul]
  | some i =>
    change KoszulWick.sign (theta k i) = koszulSign k 1 • theta k i
    rw [theta,CliffordAlgebra.involute_ι,sign_one,neg_one_smul]

variable (P : Palette k I)

theorem grade_basic (z : P.S × ℤ) :
    grade (P.basic z) = koszulSign k (wt false P.g z+1) • P.basic z := by
  rw [P.basic_eq]
  change KoszulWick.sign (period k z.2 • z.1.val) = _ • period k z.2 • z.1.val
  rw [map_smul,P.repr_sign,smul_comm (period k z.2),
    show wt false P.g z + 1 = (P.g z.1+1) + 2*z.2 by simp only [wt,step];omega,
    sign_even]

include P in
theorem grade_piece {x : Exterior k I} {d : ℤ} (hx : x ∈ piece k I d) :
    grade x = koszulSign k d • x := by
  classical
  have v := P.basic.linearCombination_repr x
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at v
  conv_lhs => rw [← v,map_sum]
  conv_rhs => rw [← v,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  have f : wt false P.g z + 1 = d := P.evenFrame.support (n:=d) (x:=x) hx z hz
  rw [map_smul,grade_basic,f,smul_comm]

def gradeQ : Module.End k (Aug k (Exterior k I)) :=
  (HigherReconstruction.ContactFormal.NormalizedBar.scalars k (Exterior k I)).liftQ
    ((norm (k:=k) (A:=Exterior k I)).comp grade) (by
    refine (Submodule.span_le (R:=k) (s:=({1} : Set (Exterior k I)))).mpr ?_
    intro x hx
    have o : x = 1 := Set.mem_singleton_iff.mp hx
    change norm (grade x) = 0
    rw [o,grade_one,norm_one])

theorem gradeQ_norm (x : Exterior k I) : gradeQ (norm x) = norm (grade x) := rfl

#print axioms same_theta
#print axioms grade_basic
#print axioms grade_piece
#print axioms gradeQ_norm
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! The mixed rule is an operator on the normalized tensor over k.
For an earlier input slot, the surviving sign occurs only when there
is an odd number of later logarithmic-period derivations. -/

variable (P : Palette k I)

def signedRead (q : ℤ) (c : Option I) : Aug k (Exterior k I) →ₗ[k] Exterior k I :=
  if q%2=0 then trueRead P c else -((trueRead P c).comp gradeQ)

theorem signedRead_raw (q : ℤ) (c : Option I) (x : Exterior k I)
    (d : ℤ) (hx : grade x = koszulSign k d • x) :
    signedRead P q c (norm x) =
      koszulSign k (q * (1-d)) • trueRead P c (norm x) := by
  rw [signedRead,flipSign]
  split
  · exact (one_smul k _).symm
  · rw [LinearMap.neg_apply,LinearMap.comp_apply,gradeQ_norm,hx,map_smul,map_smul,neg_smul]

def signedOrder (c : Fin n → Option I) :
    Word k (Exterior k I) n →ₗ[k] Exterior k I :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin k n (Exterior k I)).compLinearMap
    (fun i => signedRead P (later c i) (c i)))

def average (c : Fin n → Option I) : Word k (Exterior k I) n →ₗ[k] Exterior k I :=
  ((n.factorial:k)⁻¹) • ∑ e : Equiv.Perm (Fin n), signedOrder P (c ∘ e)

theorem ordered_apply (c : Fin n → Option I) (x : Fin n → Exterior k I) :
    signedOrder P c (letterTensor x) =
      (List.ofFn fun i => signedRead P (later c i) (c i) (norm (x i))).prod := by
  rw [signedOrder,letterTensor,PiTensorProduct.lift.tprod,MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply]

theorem unsigned_apply (c : Fin n → Option I) (x : Fin n → Exterior k I) :
    orderedCoordinate (trueRead P) c (letterTensor x) =
      (List.ofFn fun i => trueRead P (c i) (norm (x i))).prod := by
  rw [orderedCoordinate,letterTensor,PiTensorProduct.lift.tprod,MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply]

theorem product_smul {A : Type} [Ring A] [Algebra k A] (r : Fin n → k) (x : Fin n → A) :
    (List.ofFn fun i => r i • x i).prod = (∏ i, r i) • (List.ofFn x).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,Fin.prod_univ_succ,
      ih (fun i => r i.succ) (fun i => x i.succ),smul_mul_assoc,mul_smul_comm,smul_smul]

theorem tensor_formula (c : Fin n → Option I) (d : Fin n → ℤ) (x : Fin n → Exterior k I)
    (a : ∀ i, grade (x i) = koszulSign k (d i) • x i) :
    signedOrder P c (letterTensor x) =
      koszulSign k (coord c + tensorCross c d + suspend d) •
        orderedCoordinate (trueRead P) c (letterTensor x) := by
  rw [ordered_apply,unsigned_apply,signs]
  have h : (fun i => signedRead P (later c i) (c i) (norm (x i))) =
      fun i => koszulSign k (later c i * (1-d i)) • trueRead P (c i) (norm (x i)) :=
    funext fun i => signedRead_raw P _ _ _ _ (a i)
  rw [h,product_smul,sum_sign]

theorem homogeneous_formula (c : Fin n → Option I) (d : Fin n → ℤ) (x : Fin n → Exterior k I)
    (a : ∀ i, x i ∈ piece k I (d i)) :
    signedOrder P c (letterTensor x) =
      koszulSign k (coord c + tensorCross c d + suspend d) •
        orderedCoordinate (trueRead P) c (letterTensor x) :=
  tensor_formula P c d x (fun i => grade_piece P (a i))

theorem pure_order (a : Fin n → I) :
    signedOrder P (some ∘ a) = orderedCoordinate (trueRead P) (some ∘ a) := by
  apply lin_ext
  intro x
  rw [ordered_apply,unsigned_apply]
  simp [signedRead,later,periodFlag]

theorem pure_average (a : Fin n → I) :
    average P (some ∘ a) = averageAxis P (some ∘ a) := by
  rw [average,averageAxis]
  congr 1
  exact Finset.sum_congr rfl (fun e _ => pure_order P (a ∘ e))

#print axioms homogeneous_formula
#print axioms pure_average
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! Projection on true divided words. The mixed sign is not removed
on arbitrary inputs: it is the multiplicative unit on the coordinates
where the ordered derivatives have nonzero value. -/

variable (P : Palette k I)

theorem signed_axis (c : Fin n → Option I) (u : onePeriod c) (i : Fin n) (a : Option I) :
    signedRead P (later c i) (c i) (norm (axis k a)) =
      trueRead P (c i) (norm (axis k a)) := by
  rw [signedRead_raw P _ _ _ _ (grade_axis a),true_value]
  by_cases h : c i = a
  · rw [if_pos h]
    cases a with
    | none => rw [no_later u h,zero_mul,sign_zero,one_smul]
    | some j => rw [axisDegree,sub_self,mul_zero,sign_zero,one_smul]
  · rw [if_neg h,smul_zero]

theorem signed_letters (c labels : Fin n → Option I) (u : onePeriod c) :
    signedOrder P c (letterTensor (axis k ∘ labels)) =
      orderedCoordinate (trueRead P) c (letterTensor (axis k ∘ labels)) := by
  rw [ordered_apply,unsigned_apply]
  simp only [Function.comp_apply,signed_axis P c u]

theorem signed_divided (c labels : Fin n → Option I) (u : onePeriod c) :
    signedOrder P c (divided labels (axis k)) =
      orderedCoordinate (trueRead P) c (divided labels (axis k)) := by
  rw [divided_eval,divided_eval]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  exact signed_letters P c (labels ∘ e) u

theorem agreement (c labels : Fin n → Option I) (u : onePeriod c) :
    average P c (divided labels (axis k)) = averageAxis P c (divided labels (axis k)) := by
  rw [average,averageAxis,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,LinearMap.sum_apply]
  exact congrArg (((n.factorial:k)⁻¹) • ·) (Finset.sum_congr rfl fun e _ =>
    signed_divided P (c ∘ e) labels (one_reorder c u e))

theorem signed_self (c : Fin n → Option I) (u : onePeriod c) :
    average P c (divided c (axis k)) = diagonalValue (axisValue (k:=k)) c := by
  rw [agreement P c c u,averageAxis_self]

theorem signed_other (c labels : Fin n → Option I) (u : onePeriod c)
    (a : ∀ e : Equiv.Perm (Fin n), c ≠ labels ∘ e) :
    average P c (divided labels (axis k)) = 0 := by
  rw [agreement P c labels u,averageAxis_other P c labels a]

#print axioms agreement
#print axioms signed_self
#print axioms signed_other
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! Writing η as u∂ᵤ is an actual algebraic factor, not an extra
colour with value 1. Coordinates with no η have coefficient 1.
The unsuspended coefficient u is central and has even degree. -/

variable (P : Palette k I)

def naked (c : Option I) (x : Aug k (Exterior k I)) : Exterior k I :=
  period k (-(periodFlag c)) • trueRead P c x

theorem naked_factor (c : Option I) (x : Aug k (Exterior k I)) :
    trueRead P c x = period k (periodFlag c) • naked P c x := by
  rw [naked,← mul_smul,periods,add_neg_cancel]
  exact (one_smul (Periodic k) _).symm

theorem logarithmic (z : P.S × ℤ) :
    naked P none (norm (P.basic z)) = (z.2:k) • period k (z.2-1) • z.1.val := by
  rw [naked,periodFlag,trueRead,reducedEuler_norm,euler_basis,P.basic_eq,smul_comm]
  change (z.2:k) • period k (-1) • period k z.2 • z.1.val = _
  rw [← mul_smul,periods,show -1+z.2 = z.2-1 by omega]

theorem exterior (i : I) (x : Exterior k I) :
    naked P (some i) (norm x) = D k i x := by
  rw [naked,periodFlag,neg_zero,trueRead,reducedTheta_norm,same_theta]
  exact one_smul (Periodic k) _

theorem Laurent_prod (a : Fin n → ℤ) (v : Fin n → Exterior k I) :
    (List.ofFn fun i => period k (a i) • v i).prod =
      period k (∑ i, a i) • (List.ofFn v).prod := by
  induction n with
  | zero =>
    rw [List.ofFn_zero,List.prod_nil,List.ofFn_zero,List.prod_nil,Finset.univ_eq_empty,
      Finset.sum_empty]
    exact (one_smul (Periodic k) _).symm
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,Fin.sum_univ_succ,
      ih (fun i => a i.succ) (fun i => v i.succ),shift_product]

theorem local_formula (c : Fin n → Option I) (d : Fin n → ℤ) (x : Fin n → Exterior k I)
    (a : ∀ i, x i ∈ piece k I (d i)) :
    signedOrder P c (letterTensor x) =
      koszulSign k (coord c + tensorCross c d + suspend d) •
        period k (∑ i, periodFlag (c i)) •
          (List.ofFn fun i => naked P (c i) (norm (x i))).prod := by
  rw [homogeneous_formula P c d x a,unsigned_apply]
  have b : (fun i => trueRead P (c i) (norm (x i))) =
      fun i => period k (periodFlag (c i)) • naked P (c i) (norm (x i)) :=
    funext fun i => naked_factor P _ _
  rw [b,Laurent_prod]

#print axioms logarithmic
#print axioms exterior
#print axioms Laurent_prod
#print axioms local_formula
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! Literal one-source graph comparison: the normalized suspended
operator on any palette word, not only generator words. -/
open scoped Classical
open MvPowerSeries
variable (P : Palette k I)

theorem first_product (a : Fin n → I) (w : Fin n → P.S) :
    orderedCoordinate (trueRead P) (some ∘ a)
      (letterTensor (fun i => (w i).val)) =
    Graph.run P (Graph.Star.targets a) (List.ofFn w) := by
  rw [unsigned_apply]
  simp only [Function.comp_apply,trueRead,reducedTheta_norm,same_theta]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,Graph.Star.targets,List.ofFn_succ,List.ofFn_succ]
    change D k (a 0) (w 0).val *
      (List.ofFn (fun i : Fin n => D k (a i.succ) (w i.succ).val)).prod =
      D k (a 0) (w 0).val *
      Graph.run P (Graph.Star.targets fun i : Fin n => a i.succ)
        (List.ofFn fun i : Fin n => w i.succ)
    rw [ih]

theorem entry_signed (h : MvPowerSeries I k) (b : 3 ≤ n)
    (a : Graph.Star.Label I n) (w : Fin n → P.S) :
    P.flat ((Graph.Star.entry P (pureTwist P) h b a).eval (List.ofFn w)) =
      (-coeff a.1.val h / (n.factorial:k)) •
      signedOrder P (some ∘ (Smith.representative a.1 ∘ a.2))
        (letterTensor (fun i => (w i).val)) := by
  rw [pure_order,first_product]
  let v := Smith.representative a.1 ∘ a.2
  change P.flat ((koszulSign k (Graph.Star.crossing P (pureTwist P) v (List.ofFn w)) *
      (-coeff a.1.val h / (n.factorial:k))) •
      Graph.encode P (Graph.inside [[]] * Graph.run P (Graph.Star.targets v) (List.ofFn w))) = _
  rw [no_cross,sign_zero,one_mul,Graph.inside_ok _ (by simp),one_mul,map_smul,
    flat_layer P (Graph.run_degree _ _ _)]

def averagedH (h : MvPowerSeries I k) (n : ℕ) :
    Word k (Exterior k I) n →ₗ[k] Exterior k I :=
  ∑ α : ↥(Smith.layer I n), (-coeff α.val h) • average P (some ∘ Smith.representative α)

theorem first_equal (h : MvPowerSeries I k) (b : 3 ≤ n) (w : Fin n → P.S) :
    P.flat (Graph.correction (Graph.Star.nodes P (pureTwist P) h b) (List.ofFn w)) =
    averagedH P h n (letterTensor (fun i => (w i).val)) := by
  rw [Graph.correction,Graph.Star.nodes,List.map_map,Finset.sum_map_toList,
    Fintype.sum_prod_type,map_sum,averagedH,LinearMap.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro α _
  rw [map_sum,LinearMap.smul_apply,average,LinearMap.smul_apply,LinearMap.sum_apply,
    Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro σ _
  simp only [Function.comp_apply,entry_signed,div_eq_mul_inv,smul_smul]
  rfl

#print axioms first_product
#print axioms entry_signed
#print axioms first_equal
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! Restore all integral Laurent exponents. For a one-vertex term
the output coefficient really is u¹ times the product of the input powers,
including negative powers. -/
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open scoped Classical
open MvPowerSeries
variable (P : Palette k I)

theorem normalized_shift (a : Fin n → I) (w : Fin n → Exterior k I) (r : Fin n → ℤ) :
    signedOrder P (some ∘ a) (letterTensor (fun i => period k (r i) • w i)) =
    period k (∑ i, r i) • signedOrder P (some ∘ a) (letterTensor w) := by
  rw [pure_order,unsigned_apply,unsigned_apply]
  simp only [Function.comp_apply,trueRead,reducedTheta_norm,same_theta]
  have y : (fun i => D k (a i) (period k (r i) • w i)) =
      fun i => period k (r i) • D k (a i) (w i) :=
    funext fun i => (Graph.diff k (a i)).map_smul (period k (r i)) (w i)
  rw [y,Laurent_prod]

theorem average_shift (a : Fin n → I) (w : Fin n → Exterior k I) (r : Fin n → ℤ) :
    average P (some ∘ a) (letterTensor (fun i => period k (r i) • w i)) =
    period k (∑ i, r i) • average P (some ∘ a) (letterTensor w) := by
  rw [average,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.sum_apply,smul_comm (period k (∑ i,r i))]
  apply congrArg (((n.factorial:k)⁻¹) • ·)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro e _
  exact normalized_shift P (a ∘ e) w r

theorem first_shift (h : MvPowerSeries I k) (b : 3 ≤ n) (w : Fin n → P.S × ℤ) :
    averagedH P h n (letterTensor (P.basic ∘ w)) =
      period k (∑ i, (w i).2) • P.flat (Graph.correction (Graph.Star.nodes P (pureTwist P) h b)
        (List.ofFn (fun i => (w i).1))) := by
  have e : P.basic ∘ w = fun i => period k (w i).2 • (w i).1.val :=
    funext fun i => P.basic_eq (w i)
  rw [e,first_equal,averagedH,LinearMap.sum_apply,LinearMap.sum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro α _
  rw [LinearMap.smul_apply,LinearMap.smul_apply,average_shift,smul_comm]

def firstRow (h : MvPowerSeries I k) (w : List P.S) : Letters k P.S :=
  if b : 3 ≤ w.length then
    Graph.correction (Graph.Star.nodes P (pureTwist P) h b) w else 0

theorem firstGrade (h : MvPowerSeries I k) (w : List P.S) (i : P.S)
    (hi : i ∈ (firstRow P h w).support) : P.g i = degree P.g w - 1 := by
  rw [firstRow] at hi
  split at hi
  · rename_i b
    obtain ⟨A,u,a⟩ := Graph.witness hi
    have d := (A.support a).2
    rw [Graph.Star.one _ _ _ b _ u] at d
    omega
  · simp at hi

theorem shifted_read (p : ℤ) (x : Letters k P.S) :
    P.basic.repr.symm (place p x) = period k p • P.flat x := by
  have q : place 0 x = P.basic.repr (P.flat x) := by
    rw [← at_zero,LinearEquiv.apply_symm_apply]
  rw [← shift_place,q,P.shift_basic,LinearEquiv.symm_apply_apply]

theorem first_unit (h : MvPowerSeries I k) (w : List (P.S × ℤ)) :
    HigherReconstruction.Characteristic.Unfold.lift false P.g P.g 1 (firstRow P h) w =
      place (1 + (w.map Prod.snd).sum) (firstRow P h (w.map Prod.fst)) := by
  let x := firstRow P h (w.map Prod.fst)
  rw [HigherReconstruction.Characteristic.Unfold.lift,even_sign,one_smul]
  change HigherReconstruction.Characteristic.Unfold.move _ _ _ x = place _ x
  conv_lhs => rw [← Finsupp.sum_single x,map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single x,map_finsuppSum]
  apply Finsupp.sum_congr
  intro i hi
  rw [move_single,place_single,degree_wt,origin,charge,step,
    firstGrade P h (w.map Prod.fst) i hi]
  rw [show (degree P.g (w.map Prod.fst) + 2*(w.map Prod.snd).sum + 1 -
    (degree P.g (w.map Prod.fst) - 1)) / 2 = 1 + (w.map Prod.snd).sum by omega]

theorem quantization_first (h : MvPowerSeries I k) (b : 3 ≤ n) (w : Fin n → P.S × ℤ) :
    P.basic.repr.symm (HigherReconstruction.Characteristic.Unfold.lift false P.g P.g 1 (firstRow P h) (List.ofFn w)) =
      period k 1 • averagedH P h n (letterTensor (P.basic ∘ w)) := by
  rw [first_unit,shifted_read,first_shift P h b,← mul_smul,periods,
    List.map_ofFn,List.map_ofFn,List.sum_ofFn,firstRow,
    dif_pos (by simpa only [List.length_ofFn] using b)]
  simp only [List.length_ofFn, Function.comp_def]

#print axioms first_shift
#print axioms first_unit
#print axioms quantization_first
end HigherReconstruction.ContactFormal.HKR.CF
