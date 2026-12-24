import HigherReconstruction.PaperJoins.Sec031OriginalOddMoveWithActualPhysicalCut
import HigherReconstruction.DiagonalAngularStarTests

/-! A genuine family of original one-vertex stars: the Euler slot, every
integral Laurent power and every original exterior PBW label. On unary words
the original ordinary/suspended move is the identity. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]

theorem original_even_euler_unary_all31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (r s : ℤ) (x : P.S) :
    Unsuspend.component A o P [⟨{none},r,0⟩] [(x,s)] =
      Finsupp.single (x,s+r) (s:k) := by
  classical
  let j : Weight.Key I := ⟨{none},r,0⟩
  have h := congrFun (original_signed_singleton_is_cut31 A o P j) [(x,s)]
  change koszulSign k (Unsuspend.twist (Unsuspend.susp P) [(x,s)]) •
    Unsuspend.component A o P [j] [(x,s)] = _ at h
  have e : Unsuspend.twist (Unsuspend.susp P) [(x,s)] = 0 := by simp [Unsuspend.twist]
  rw [e,show koszulSign k (0:ℤ) = (1:k) by rfl,one_smul] at h
  change Unsuspend.component A o P [j] [(x,s)] = _
  rw [h]
  have cal := Star.singleton_euler P o r (fun _ : Fin 1 => (x,s))
  have word : List.ofFn (fun _ : Fin 1 => (x,s)) = [(x,s)] := by simp [List.ofFn_succ]
  rw [word] at cal
  have rd := congrArg (fun z => P.basic.repr z) cal
  change P.basic.repr (P.basic.repr.symm _) =
      P.basic.repr ((s:k) • period k r • P.basic (x,s)) at rd
  rw [LinearEquiv.apply_symm_apply,map_smul,← P.shift_basic,P.basic.repr_self,
    shift_single,Finsupp.smul_single,smul_eq_mul,mul_one] at rd
  exact rd

private def unaryWeight31 {k : Type} [Field k] (v : Fin 2) (z : k) : k :=
  ∏ h : Fin 2, if h = v then 1 else (z-(h.val:k))/((v.val:k)-(h.val:k))

private theorem halfway31 (i : Fin 2) : unaryWeight31 i ((1:k)/2) = (1:k)/2 := by
  fin_cases i <;> norm_num [unaryWeight31,Fin.prod_univ_succ]

/-- The actual interpolated odd table, not a hypothetical Euler derivation.
All PBW inputs, not only powers of q multiplying the unit. -/
theorem original_odd_euler_unary_all31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (r b : ℤ) (x : P.S) :
    physicalOddCF31 A o P [⟨{none},r,0⟩] [(x,b)] =
      Finsupp.single (x,b+2*r) ((b:k)/2) := by
  classical
  let j : Weight.Key I := ⟨{none},r,0⟩
  let e := b/2
  by_cases h : b%2=0
  · have eb : 2*e=b := by dsimp [e]; omega
    have hb : 2*(e+r)=b+2*r := by omega
    have ec : (e:k)=(b:k)/2 := by
      apply (eq_div_iff (by norm_num : (2:k) ≠ 0)).mpr
      exact_mod_cast (show e*2=b by omega)
    have ev := physicalOdd_evenInputs31 A o P [j] [(x,e)]
    simp only [List.map_cons,List.map_nil,eb] at ev
    rw [ev,original_even_euler_unary_all31,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,hb,ec]
  · have hb : b%2=1 := by omega
    have he : 2*e+1=b := by dsimp [e]; omega
    have hc : 2*(e:k)+1=(b:k) := by exact_mod_cast he
    have no : ¬∀ a ∈ [(x,b)], a.2%2=0 := by simpa using h
    let D : Fin 1 → (P.S × ℤ) := [(x,b)].get
    let t (v : Fin 1 → Fin 2) (i : Fin 1) : ℤ := (D i).2/2 + ((v i).val:ℤ)
    let z (i : Fin 1) : k := (((D i).2%2:ℤ):k)/2
    let U := Unsuspend.component A o P [j]
    let E (v : Fin 1 → Fin 2) := Finsupp.lmapDomain k k
       (fun a : P.S × ℤ => (a.1,2*a.2+b-2*(∑ i : Fin 1,t v i)))
       (U (List.ofFn fun i : Fin 1 => ((D i).1,t v i)))
    have R (v : Fin 1 → Fin 2) :
        E v = Finsupp.single (x,b+2*r) ((e + ((v 0).val:ℤ):ℤ):k) := by
      let a : ℤ := e + ((v 0).val:ℤ)
      have word : List.ofFn (fun i : Fin 1 => ((D i).1,t v i)) = [(x,a)] := by
        simp [List.ofFn_succ,D,t,a,e]
      have total : (∑ i : Fin 1,t v i) = a := by rw [Fin.sum_univ_one]; rfl
      dsimp only [E,U]
      rw [word,total,original_even_euler_unary_all31,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
      rw [show 2*(a+r)+b-2*a=b+2*r by ring]
    have W (v : Fin 1 → Fin 2) : (∏ i : Fin 1,unaryWeight31 (v i) (z i)) = (1:k)/2 := by
      rw [Fin.prod_univ_one]
      have ez : z 0 = (1:k)/2 := by
        change ((b%2:ℤ):k)/2 = (1:k)/2
        rw [hb]
        norm_num
      rw [ez,halfway31]
    unfold physicalOddCF31
    dsimp only
    rw [if_neg no]
    simp only [cross_one,show Weight.χ k 0 = 1 by rfl,one_smul,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    change (∑ v : Fin 1 → Fin 2, (∏ i,unaryWeight31 (v i) (z i)) • E v) = _
    simp_rw [W,R]
    let f : Fin 2 → (P.S × ℤ →₀ k) := fun n =>
      ((1:k)/2) • Finsupp.single (x,b+2*r) ((e+(n.val:ℤ):ℤ):k)
    change (∑ v : Fin 1 → Fin 2, f ((Equiv.funUnique (Fin 1) (Fin 2)) v)) = _
    rw [Equiv.sum_comp,Fin.sum_univ_two]
    simp only [f,Finsupp.smul_single,smul_eq_mul,← Finsupp.single_add,Int.cast_add]
    congr 1
    norm_num
    linear_combination hc/2


/-- The true unary graph operator on a homogeneous Fourier slice, via its
actual singleton coefficients and linear extension. Here the unshifted
exterior product can have an arbitrary number of nonzero PBW labels. -/
private theorem original_euler_on_shifted_slice31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (r s : ℤ) (a : P.S × ℤ →₀ k) (ha : ∀ z ∈ a.support, z.2 = 0) :
    Finsupp.linearCombination k
      (fun z => physicalOddCF31 A o P [⟨{none},r,0⟩] [z]) (shift s (double a)) =
      ((s:k)/2) • shift (s+2*r) (double a) := by
  classical
  let U : (P.S × ℤ →₀ k) →ₗ[k] (P.S × ℤ →₀ k) :=
    Finsupp.linearCombination k (fun z => physicalOddCF31 A o P [⟨{none},r,0⟩] [z])
  let M : (P.S × ℤ →₀ k) →ₗ[k] (P.S × ℤ →₀ k) :=
    ((s:k)/2) • ((shift (s+2*r)).comp double)
  change (U.comp ((shift s).comp double)) a = M a
  conv_lhs => rw [← Finsupp.sum_single a,map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a,map_finsuppSum]
  apply Finsupp.sum_congr
  rintro ⟨x,t⟩ hx
  have ht : t = 0 := ha (x,t) hx
  subst t
  simp [U,M,LinearMap.comp_apply,LinearMap.smul_apply,
    original_odd_euler_unary_all31,Finsupp.smul_single,smul_eq_mul,mul_comm]

private theorem underlying_clifford_basis_product_coeff31 (P : Palette k I)
    (x y : P.S) (i j : ℤ) :
    P.odd.repr (P.odd (x,i)*P.odd (y,j)) =
      koszulSign k (i*(P.g y+1)) •
        shift (i+j) (double (P.basic.repr (x.val*y.val))) := by
  rw [P.odd_eq,P.odd_eq,side_mul _ _ _ _ _ (P.repr_sign y),map_smul,P.odd_translate]

/-- Leibniz on the *actual* original odd square-root Clifford algebra,
for all Laurent weights and all PBW exterior labels. Both sides use the
identical original graph unary row, not a chosen cohomology representative. -/
theorem original_odd_euler_graph_leibniz31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (r : ℤ) (x y : P.S) (i j : ℤ) :
    Finsupp.linearCombination k (fun z => physicalOddCF31 A o P [⟨{none},r,0⟩] [z])
       (P.odd.repr (P.odd (x,i)*P.odd (y,j))) =
      P.odd.repr (P.odd.repr.symm (physicalOddCF31 A o P [⟨{none},r,0⟩] [(x,i)]) *
                    P.odd (y,j)) +
      P.odd.repr (P.odd (x,i) *
                    P.odd.repr.symm (physicalOddCF31 A o P [⟨{none},r,0⟩] [(y,j)])) := by
  classical
  rw [original_odd_euler_unary_all31,original_odd_euler_unary_all31,unrepr,unrepr,
      smul_mul_assoc,mul_smul_comm,map_smul,map_smul]
  rw [underlying_clifford_basis_product_coeff31 P x y i j,
      underlying_clifford_basis_product_coeff31 P x y (i+2*r) j,
      underlying_clifford_basis_product_coeff31 P x y i (j+2*r),map_smul,
      original_euler_on_shifted_slice31 A o P r (i+j) _ (P.product_zero x y)]
  have signEq : koszulSign k ((i+2*r)*(P.g y+1)) = koszulSign k (i*(P.g y+1)) := by
    apply HigherReconstruction.Characteristic.Unfold.sign_congr
    rw [show (i+2*r)*(P.g y+1) = i*(P.g y+1)+2*(r*(P.g y+1)) by ring]
    unfold Int.ModEq
    omega
  rw [signEq,show i+2*r+j=i+j+2*r by ring,show i+(j+2*r)=i+j+2*r by ring,
      smul_comm (koszulSign k (i*(P.g y+1))) (((i+j:ℤ):k)/2),
      ← add_smul,Int.cast_add,add_div]

#print axioms original_odd_euler_graph_leibniz31

#print axioms original_even_euler_unary_all31
#print axioms original_odd_euler_unary_all31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
