import HigherReconstruction.HHBCSourceArity
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
open Collector TargetAction DiscChart Grid.Sym
open scoped TensorProduct Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {W m : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
local notation "B" => Mixed.Grade k I W 1
local notation "T" => S k I W 1
local notation "J" => SourceFixed k I W

def castJ {a b : ℕ} (e : a=b) : J a ≃ₗ[k] J b := by subst b; exact LinearEquiv.refl k _

omit [CharZero k] [Fintype I] in
theorem castJ_read {a b : ℕ} (e : a=b) (z : J a) :
    (castJ e z).val = castT e z.val := by
  subst b
  simp [castJ,castT,PiTensorProduct.reindex_refl]

def asFixed (o : Weight.Labels I) (m : ℕ) : J (m+1) →ₗ[k] J m :=
  match m with
  | 0 => 0
  | n+1 => (castJ (show 1+n=n+1 by omega)).toLinearMap.comp
      ((Q₂fixed o n).comp (castJ (show n+1+1=2+n by omega)).toLinearMap)

theorem asFixed_read (o : Weight.Labels I) (m : ℕ) (z : J (m+1)) :
    (asFixed o m z).val = orderedBinary o m z.val := by
  cases m with
  | zero => simp [asFixed,ordered_zero]
  | succ n =>
    simp only [asFixed,LinearMap.comp_apply,LinearEquiv.coe_coe,castJ_read]
    rw [← ordered_eq_fixed o _ (show 1+n=n+1 by omega),castJ_read,castT_cancel]

omit [CharZero k] [Fintype I] in
theorem parity_commutes (π : Equiv.Perm (Fin m)) :
    (act (k:=k) B π).comp (parityOrdered m) = (parityOrdered m).comp (act B π) := by
  refine TargetAction.tensor_ext (k:=k) B (m:=m) (Z:=T m) ?_
  intro d x
  let z : Fin m → Sigma B := fun i => ⟨d i,x i⟩
  change act B π (parityOrdered m (packedTensor z)) =
    parityOrdered m (act B π (packedTensor z))
  rw [parityOrdered_at,map_smul,packed_act,map_smul,parityOrdered_at,smul_smul,smul_smul]
  have e : (∑ i, ((z ∘ π) i).1) = ∑ i, (z i).1 := Equiv.sum_comp π _
  rw [e,mul_comm]

def parityFixed (m : ℕ) : J m →ₗ[k] J m :=
  ((parityOrdered m).comp (J m).subtype).codRestrict _ (by
    intro z
    apply (Action.stable_iff _ _).mpr
    intro π
    change act B π (parityOrdered m z.val) = parityOrdered m z.val
    rw [← LinearMap.comp_apply,parity_commutes,LinearMap.comp_apply]
    exact congrArg (parityOrdered m) ((Action.stable_iff _ _).mp z.property π))

omit [CharZero k] [Fintype I] in
theorem parityFixed_read (z : J m) : (parityFixed m z).val = parityOrdered m z.val := rfl

private theorem leftWidth (l r : ℕ) : (l+1)+r=(l+r)+1 := by omega
private theorem rightWidth (l r : ℕ) : l+(r+1)=(l+r)+1 := by omega

def inputLeftFixed (l r : ℕ) : J ((l+r)+1) →ₗ[k] J (l+1) ⊗[k] J r :=
  fixedCut.comp (castJ (leftWidth l r).symm).toLinearMap

def inputRightFixed (l r : ℕ) : J ((l+r)+1) →ₗ[k] J l ⊗[k] J (r+1) :=
  fixedCut.comp (castJ (rightWidth l r).symm).toLinearMap

omit [Fintype I] in
theorem inputLeftFixed_read {l r : ℕ} (z : J ((l+r)+1)) :
    TensorProduct.map (J (l+1)).subtype (J r).subtype (inputLeftFixed l r z) = inputLeft l r z.val := by
  simp only [inputLeftFixed,LinearMap.comp_apply,LinearEquiv.coe_coe,fixedCut_read,castJ_read,inputLeft]

omit [Fintype I] in
theorem inputRightFixed_read {l r : ℕ} (z : J ((l+r)+1)) :
    TensorProduct.map (J l).subtype (J (r+1)).subtype (inputRightFixed l r z) = inputRight l r z.val := by
  simp only [inputRightFixed,LinearMap.comp_apply,LinearEquiv.coe_coe,fixedCut_read,castJ_read,inputRight]

def outputIncl (l r : ℕ) : J l ⊗[k] J r →ₗ[k] T l ⊗[k] T r :=
  TensorProduct.map (J l).subtype (J r).subtype

omit [Fintype I] in
theorem outputIncl_inj (l r : ℕ) : Function.Injective (outputIncl (k:=k) (I:=I) (W:=W) l r) := by
  let R (n : ℕ) : T n →ₗ[k] J n := ((Nat.factorial n:k)⁻¹) • sourceOrbit n
  have hr (n : ℕ) : (R n).comp (J n).subtype = LinearMap.id := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change ((Nat.factorial n:k)⁻¹) • Action.orbit (TargetAction.signed (k:=k) B n) z.val = z.val
    rw [Action.orbit_scale _ z.property,Fintype.card_perm,Fintype.card_fin,inv_smul_smul₀]
    exact_mod_cast Nat.factorial_ne_zero n
  let f := R l
  let g := R r
  have hf : f.comp (J l).subtype = LinearMap.id := hr l
  have hg : g.comp (J r).subtype = LinearMap.id := hr r
  intro x y e
  have E := congrArg (TensorProduct.map f g) e
  unfold outputIncl at E
  rwa [← LinearMap.comp_apply,← LinearMap.comp_apply,← TensorProduct.map_comp,hf,hg,
    TensorProduct.map_id,LinearMap.id_apply,LinearMap.id_apply] at E

omit [CharZero k] in
private theorem map_read {UA UB UC UD UAp UBp UCp UDp : Type}
    [AddCommGroup UA] [Module k UA] [AddCommGroup UB] [Module k UB]
    [AddCommGroup UC] [Module k UC] [AddCommGroup UD] [Module k UD]
    [AddCommGroup UAp] [Module k UAp] [AddCommGroup UBp] [Module k UBp]
    [AddCommGroup UCp] [Module k UCp] [AddCommGroup UDp] [Module k UDp]
    (f : UA →ₗ[k] UC) (g : UB →ₗ[k] UD) (f' : UAp →ₗ[k] UCp) (g' : UBp →ₗ[k] UDp)
    (a : UA →ₗ[k] UAp) (b : UB →ₗ[k] UBp) (c : UC →ₗ[k] UCp) (d : UD →ₗ[k] UDp)
    (h : c.comp f = f'.comp a) (j : d.comp g = g'.comp b) (x : UA ⊗[k] UB) :
    TensorProduct.map c d (TensorProduct.map f g x) =
      TensorProduct.map f' g' (TensorProduct.map a b x) := by
  rw [← LinearMap.comp_apply,← LinearMap.comp_apply,← TensorProduct.map_comp,h,j,TensorProduct.map_comp]

theorem fixed_binary_deconcat (o : Weight.Labels I) {l r : ℕ} (z : J ((l+r)+1)) :
    fixedCut (asFixed o (l+r) z) =
      TensorProduct.map (asFixed o l) (LinearMap.id : J r →ₗ[k] J r) (inputLeftFixed l r z) +
      TensorProduct.map (parityFixed l) (asFixed o r) (inputRightFixed l r z) := by
  apply outputIncl_inj l r
  unfold outputIncl
  rw [fixedCut_read,asFixed_read,map_add]
  have h (m : ℕ) : (J m).subtype.comp (asFixed o m) =
      (orderedBinary o m).comp (J (m+1)).subtype := LinearMap.ext (asFixed_read o m)
  have j : (J l).subtype.comp (parityFixed l) =
      (parityOrdered l).comp (J l).subtype := rfl
  have e : (J r).subtype.comp LinearMap.id = LinearMap.id.comp (J r).subtype := by simp
  have el := map_read (UA:=J (l+1)) (UB:=J r) (UC:=J l) (UD:=J r) (UAp:=T (l+1)) (UBp:=T r) (UCp:=T l) (UDp:=T r) (asFixed o l) (LinearMap.id : J r →ₗ[k] J r)
    (orderedBinary o l) (LinearMap.id : T r →ₗ[k] T r)
    (J (l+1)).subtype (J r).subtype (J l).subtype (J r).subtype
    (h l) e (inputLeftFixed l r z)
  have er := map_read (UA:=J l) (UB:=J (r+1)) (UC:=J l) (UD:=J r) (UAp:=T l) (UBp:=T (r+1)) (UCp:=T l) (UDp:=T r) (parityFixed l) (asFixed o r)
    (parityOrdered l) (orderedBinary o r)
    (J l).subtype (J (r+1)).subtype (J l).subtype (J r).subtype
    j (h r) (inputRightFixed l r z)
  rw [el,er,inputLeftFixed_read,inputRightFixed_read]

  exact LinearMap.congr_fun (source_binary_deconcat o l r) z.val

#print axioms asFixed_read
#print axioms fixed_binary_deconcat
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
end
