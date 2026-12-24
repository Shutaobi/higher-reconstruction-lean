import HigherReconstruction.PaperJoins.Sec031OriginalFirstTaylorFromActualMixedAndCliffordCuts
import HigherReconstruction.HHBarMonoOddMul
import HigherReconstruction.HHAngularCFTyped

/-! No law is assumed about the original physical operator. Each individual
sample of its empty-source, two-ground interpolation can be evaluated on the
true Clifford PBW basis, at arbitrary integral inputs and sample exponents. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap
open scoped Classical BigOperators

section Generic
variable {k S : Type} [Field k]
private theorem physical_sample_unshift31 (s n : ℤ) (c : S × ℤ →₀ k) :
    Finsupp.lmapDomain k k (fun z : S × ℤ => (z.1,2*z.2+n-2*s)) (shift s c) =
      shift n (double c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single z r =>
    rcases z with ⟨x,j⟩
    simp only [shift_single,double_single,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    rw [show 2*(j+s)+n-2*s = 2*j+n by ring]
end Generic

universe u
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]

/-- The unsuspended multiplication used in the *actual* even CF table,
read at a possibly shifted sample, yields the same original odd section
at total Fourier charge i+j, independently of the two sample nodes. -/
theorem original_nullary_binary_sample31 (P : Palette k I)
    (x y : P.S) (i j s t : ℤ) :
    Finsupp.lmapDomain k k (fun z : (P.S × ℤ) => (z.1,2*z.2+(i+j)-2*(s+t)))
      (Unsuspend.μ P [(x,s),(y,t)]) =
        P.odd.repr (side (i+j) (x.val*y.val)) := by
  change Finsupp.lmapDomain k k _ (P.basic.repr (P.basic (x,s) * P.basic (y,t))) = _
  rw [P.basic_eq, P.basic_eq]
  simp only [Palette.even]
  rw [shift_product, ← P.shift_basic, ← P.odd_translate]
  exact physical_sample_unshift31 (s+t) (i+j) (P.basic.repr (x.val*y.val))

/-- Once its PBW crossing sign is included, every individual interpolation
sample is precisely multiplication of the two original Clifford basis elements,
not a new multiplication, and not merely its restriction to even inputs. -/
theorem original_nullary_signed_binary_sample31 (P : Palette k I)
    (x y : P.S) (i j s t : ℤ) :
    Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true
      (fun a : P.S => (P.size a:ℤ)) [(x,i),(y,j)]) •
      (Finsupp.lmapDomain k k (fun z : (P.S × ℤ) => (z.1,2*z.2+(i+j)-2*(s+t)))
        (Unsuspend.μ P [(x,s),(y,t)])) =
          P.odd.repr (P.odd (x,i) * P.odd (y,j)) := by
  rw [original_nullary_binary_sample31,P.odd_eq,P.odd_eq,side_mul _ _ _ _ _ (P.repr_sign y),
    map_smul]
  have h : HigherReconstruction.Characteristic.Unfold.cross true
      (fun a : P.S => (P.size a:ℤ)) [(x,i),(y,j)] = i*(P.g y+1) := by
    simp [HigherReconstruction.Characteristic.Unfold.cross,step,origin,degree,Palette.g]
  rw [h]
  rfl


/-- The weights here are definitionally those in physicalOddCF31 at d=2.
Unlike an interpolation identity for a hypothetical Taylor table, the
computation is over the real nine sample indices used by the binary row. -/
private def binaryLagrange31 {k : Type} [Field k] (j : Fin 3) (z : k) : k :=
  ∏ h : Fin 3, if h=j then 1 else (z-(h.val:k))/((j.val:k)-(h.val:k))

private theorem binary_partition_one31 {k : Type} [Field k] [CharZero k] (z : k) :
    (∑ j : Fin 3, binaryLagrange31 j z) = 1 := by
  classical
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  have d20 : (2 : Fin 3) ≠ 0 := by decide
  have d21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [binaryLagrange31, Fin.sum_univ_succ, Fin.prod_univ_succ]
  simp only [if_neg d20,if_neg d21,if_neg d12,if_neg d02]
  ring

private theorem binary_partition_grid31 {k : Type} [Field k] [CharZero k] (z : Fin 2 → k) :
    (∑ v : Fin 2 → Fin 3, ∏ i : Fin 2, binaryLagrange31 (v i) (z i)) = 1 := by
  classical
  rw [← Fintype.prod_sum (fun i : Fin 2 => fun j : Fin 3 => binaryLagrange31 j (z i))]
  simp [binary_partition_one31]

universe v
variable {K : Type v} [Field K] [LinearOrder K]

private theorem actual_empty_other_ground31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (w : List ((P.S × ℤ))) (hw : w.length ≠ 2) :
    physicalOddCF31 A o P [] w = 0 := by
  classical
  have hoff (a : List ((P.S × ℤ))) (ha : a.length ≠ 2) : Unsuspend.μ P a = 0 := by
    match a with
    | [] | [_] | _::_::_::_ => rfl
    | [_,_] => exact (ha rfl).elim
  unfold physicalOddCF31
  dsimp only
  split <;> simp [Unsuspend.zero_component,hoff,hw]

/-- Every input pair, including mixed parity and negative Fourier powers.
Reads the actual physical empty-source table, not only its even restriction. -/
theorem actual_empty_ground_pair31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (x y : P.S) (i j : ℤ) :
    physicalOddCF31 A o P [] [(x,i),(y,j)] =
      P.odd.repr (P.odd (x,i)*P.odd (y,j)) := by
  classical
  let w : List ((P.S × ℤ)) := [(x,i),(y,j)]
  let t (v : Fin 2 → Fin 3) (a : Fin 2) : ℤ := (w.get a).2/2 + ((v a).val:ℤ)
  let z (a : Fin 2) : k := (((w.get a).2 % 2 : ℤ):k)/2
  let sx := Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true
    (fun a : P.S => (P.size a:ℤ)) w)
  let b := P.odd.repr (side (i+j) (x.val*y.val))
  have signed : sx • b = P.odd.repr (P.odd (x,i)*P.odd (y,j)) := by
    have h := original_nullary_signed_binary_sample31 P x y i j 0 0
    rw [original_nullary_binary_sample31] at h
    exact h
  by_cases even : ∀ a ∈ w, a.2 % 2 = 0
  · have hi : i % 2 = 0 := even (x,i) (by simp [w])
    have hj : j % 2 = 0 := even (y,j) (by simp [w])
    have ei : 2*(i/2)=i := by omega
    have ej : 2*(j/2)=j := by omega
    have sign1 : sx = 1 := by
      change Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true
        (fun a : P.S => (P.size a:ℤ)) [(x,i),(y,j)]) = 1
      have hcross : HigherReconstruction.Characteristic.Unfold.cross true
          (fun a : P.S => (P.size a:ℤ)) [(x,i),(y,j)] = i*(P.size y:ℤ) := by
        simp [HigherReconstruction.Characteristic.Unfold.cross,origin,step,degree]
      rw [hcross]
      change koszulSign k (i*(P.size y:ℤ)) = 1
      simpa only [ei] using (HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.sign_pair (k:=k) (i/2) (P.size y:ℤ))
    rw [sign1,one_smul] at signed
    have he := physicalOdd_evenInputs31 A o P [] [(x,i/2),(y,j/2)]
    simp only [List.map_cons,List.map_nil,ei,ej,Unsuspend.zero_component] at he
    rw [he,← signed]
    have mapEq : (fun q : (P.S × ℤ) => (q.1,2*q.2)) =
        (fun q : (P.S × ℤ) => (q.1,2*q.2+(i+j)-2*(i/2+j/2))) := by
      funext q; congr 1; omega
    rw [mapEq]
    exact original_nullary_binary_sample31 P x y i j (i/2) (j/2)
  · let row (v : Fin 2 → Fin 3) := Finsupp.lmapDomain k k
        (fun q : (P.S × ℤ) => (q.1,2*q.2+(i+j)-2*(∑ a : Fin 2,t v a)))
        (Unsuspend.μ P (List.ofFn fun a : Fin 2 => ((w.get a).1,t v a)))
    have erow (v : Fin 2 → Fin 3) : row v = b := by
      have ew : (List.ofFn fun a : Fin 2 => ((w.get a).1,t v a)) =
          [(x,t v 0),(y,t v 1)] := by
        simp [List.ofFn_succ,w]
      dsimp only [row,b]
      rw [Fin.sum_univ_two,ew]
      exact original_nullary_binary_sample31 P x y i j (t v 0) (t v 1)
    unfold physicalOddCF31
    dsimp only
    rw [if_neg even]
    simp only [Unsuspend.zero_component,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    change sx • (∑ v : Fin 2 → Fin 3,
      (∏ a : Fin 2, binaryLagrange31 (v a) (z a)) • row v) = _
    simp_rw [erow]
    rw [← Finset.sum_smul,binary_partition_grid31,one_smul]
    exact signed

/-- Equality of actual whole arrays for their zero-source multiplication. -/
theorem actual_empty_clifford_whole31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) :
    physicalOddCF31 A o P [] = fun w => match w with
      | [x,y] => P.odd.repr (P.odd x * P.odd y)
      | _ => 0 := by
  funext w
  match w with
  | [] | [_] | _::_::_::_ => exact actual_empty_other_ground31 A o P _ (by simp)
  | [(x,i),(y,j)] => exact actual_empty_ground_pair31 A o P x y i j

#print axioms actual_empty_ground_pair31
#print axioms actual_empty_clifford_whole31
#print axioms original_nullary_binary_sample31
#print axioms original_nullary_signed_binary_sample31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
