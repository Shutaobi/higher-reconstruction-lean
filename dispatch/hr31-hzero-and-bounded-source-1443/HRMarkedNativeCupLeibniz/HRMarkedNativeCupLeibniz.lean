import HigherReconstruction.HHBarCharOrderedEnds
import HigherReconstruction.HHBarSquare

/-!
# Leibniz for the actual signed raw cup

For ordinary cochain degrees r,s, let K_i be the actual signOp
on words and let t be the corestriction. Work with the exact
RawDG differential, not an abstract cup or cohomology comparison.
The cup is (f K_s) * h for the existing finite-cut convolution.
The operator below is the negative of Ordered.defect, matching
Walk's d(output) minus rhs. The internal coderivation identity
splits each internal face before or after the cut, and K_s b
contributes epsilon(s). At the shared endpoint the two terms
are identical by associativity and occur with opposite signs.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.NativeCup
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ}
set_option maxHeartbeats 2600000
set_option maxRecDepth 6200

local notation "K" => signOp (k:=k) g
local notation "eps" => koszulSign k
local notation "tau" => (corestrict (k:=k) (A:=A))
variable (D : RawDG k g)

private theorem convAddL (f f' h : Co k A) :
    conv D (f+f') h = conv D f h + conv D f' h :=
  HHBarMap.conv_add₁ D.mul f f' h

private theorem convAddR (f h h' : Co k A) :
    conv D f (h+h') = conv D f h + conv D f h' :=
  HHBarMap.conv_add₂ D.mul f h h'

private theorem convSubL (f f' h : Co k A) :
    conv D (f-f') h = conv D f h - conv D f' h :=
  HHBarMap.conv_sub₁ D.mul f f' h

private theorem convSubR (f h h' : Co k A) :
    conv D f (h-h') = conv D f h - conv D f h' :=
  HHBarMap.conv_sub₂ D.mul f h h'

private theorem convSmulL (c : k) (f h : Co k A) :
    conv D (c • f) h = c • conv D f h :=
  HHBarMap.conv_smul₁ D.mul f h c

private theorem convSmulR (c : k) (f h : Co k A) :
    conv D f (c • h) = c • conv D f h :=
  HHBarMap.conv_smul₂ D.mul f h c

private theorem convNegL (f h : Co k A) : conv D (-f) h = -conv D f h :=
  HHBarMap.conv_neg₁ D.mul f h

private theorem convNegR (f h : Co k A) : conv D f (-h) = -conv D f h :=
  HHBarMap.conv_neg₂ D.mul f h

private theorem convAssoc (f h i : Co k A) :
    conv D (conv D f h) i = conv D f (conv D h i) :=
  HHBarMap.conv_assoc D.mul D.mul D.mul D.mul D.assoc f h i

private theorem convShift (s : ℤ) (f h : Co k A) :
    (conv D f h).comp (K s) = conv D (f.comp (K s)) (h.comp (K s)) :=
  HHBarMap.conv_pre D.mul f h (show Coal (K s) from parity_coal (fun a => s*g a))

private theorem convBar (f h : Co k A) :
    (conv D f h).comp D.b =
      conv D (f.comp D.b) h + conv D (f.comp (K 1)) (h.comp D.b) := by
  have Hb : Relative LinearMap.id (K 1) D.b := D.form.2
  unfold Relative at Hb
  simp only [conv,LinearMap.comp_assoc,Hb,LinearMap.add_comp,LinearMap.comp_add]
  simp only [← LinearMap.comp_assoc,← TensorProduct.map_comp,LinearMap.comp_id]

private theorem outputConv (f h : Co k A) :
    D.d.comp (conv D f h) =
      conv D (D.d.comp f) h + conv D ((θ g 1).comp f) (D.d.comp h) := by
  have op :
      (D.d.comp (TensorProduct.lift D.mul)).comp (TensorProduct.map f h) =
      (TensorProduct.lift D.mul).comp (TensorProduct.map (D.d.comp f) h) +
        (TensorProduct.lift D.mul).comp (TensorProduct.map ((θ g 1).comp f) (D.d.comp h)) := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply,LinearMap.add_apply,TensorProduct.map_tmul,
      TensorProduct.lift.tmul]
    exact leibniz D _ _
  calc
    _ = ((D.d.comp (TensorProduct.lift D.mul)).comp
        (TensorProduct.map f h)).comp deconcat := by
      simp only [conv,LinearMap.comp_assoc]
    _ = _ := by
      rw [op,LinearMap.add_comp]
      rfl

/-- The sign is on the ordinary degree of the output, not on the degree
of the suspended letter. -/
theorem audit_theta_weight {p : ℤ} {f : Co k A} (hf : Ordered.Weight g p f) (i : ℤ) :
    (θ g i).comp f = eps (i*(p+1)) • f.comp (K i) := by
  apply HHBarMap.ext_word
  intro w
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,theta_grade i (hf w),
    signOp_word,map_smul,smul_smul,← koszulSign_add]
  rw [show i*(degree g w+p+1)=i*(p+1)+i*degree g w by ring]

private theorem thetaTau (i : ℤ) :
    (θ g i).comp tau = eps i • (tau).comp (K i) := by
  have h := Ordered.charge_shift (k:=k) (g:=g) 0 i
  have tz : (θ g 0).comp tau = tau := by
    apply LinearMap.ext
    intro v
    exact theta_zero g _
  rw [tz,zero_add] at h
  have hh : eps i • (tau).comp (K i) = eps i • (eps i • (θ g i).comp tau) :=
    congrArg (fun f : Co k A => eps i • f) h
  rw [smul_smul,sign_square,one_smul] at hh
  exact hh.symm

def auditTensorCup (s : ℤ) (f h : Co k A) : Co k A :=
  conv D (f.comp (K s)) h

def auditCupDifferential (r : ℤ) (f : Co k A) : Co k A :=
  D.d.comp f - eps r • f.comp D.b - conv D ((tau).comp (K r)) f +
    eps r • conv D (f.comp (K 1)) tau

theorem audit_cup_diff_eq_neg_defect {p : ℤ} {f : Co k A} (hf : Ordered.Weight g p f) :
    auditCupDifferential D (p+1) f = -Ordered.defect D p f := by
  unfold auditCupDifferential Ordered.defect
  rw [thetaTau (p+1),audit_theta_weight hf 1,one_mul,convSmulL,convSmulL,
    smul_smul,sign_square,one_smul]
  abel

/-- All internal unary and binary terms of the actual bar coderivation,
split on both sides of each cut. -/
theorem audit_cup_internal (s : ℤ) (f h : Co k A) :
    (auditTensorCup D s f h).comp D.b =
      eps s • conv D ((f.comp D.b).comp (K s)) h +
        conv D (f.comp (K (s+1))) (h.comp D.b) := by
  simp only [auditTensorCup,convBar,LinearMap.comp_assoc,D.form.sign s,mul_one,
    LinearMap.comp_smul,convSmulL,signOp_add]

theorem audit_cup_output {r : ℤ} (s : ℤ) {f : Co k A} (h : Co k A)
    (hf : Ordered.Weight g (r-1) f) :
    D.d.comp (auditTensorCup D s f h) =
      auditTensorCup D s (D.d.comp f) h +
        eps r • auditTensorCup D (s+1) f (D.d.comp h) := by
  have hsign : (θ g 1).comp (f.comp (K s)) = eps r • f.comp (K (s+1)) := by
    rw [← LinearMap.comp_assoc,audit_theta_weight hf 1,one_mul,
      show r-1+1=r by omega,LinearMap.smul_comp,LinearMap.comp_assoc,signOp_add,
      show 1+s=s+1 by omega]
  simp only [auditTensorCup,outputConv,hsign,convSmulL,LinearMap.comp_assoc]

/-- The only uncancelled interface terms before regrouping are the
cut-shared right end of f and left end of h. This is their exact
cancellation by the original associative dg multiplication. -/
theorem audit_cup_shared_cut (r s : ℤ) (f h : Co k A) :
    eps r • conv D (conv D (f.comp (K (s+1))) ((tau).comp (K s))) h -
        eps r • conv D (f.comp (K (s+1))) (conv D ((tau).comp (K s)) h) = 0 := by
  rw [convAssoc,sub_self]

theorem audit_raw_cup_leibniz {r : ℤ} (s : ℤ) {f : Co k A} (h : Co k A)
    (hf : Ordered.Weight g (r-1) f) :
    auditCupDifferential D (r+s) (auditTensorCup D s f h) =
      auditTensorCup D s (auditCupDifferential D r f) h +
        eps r • auditTensorCup D (s+1) f (auditCupDifferential D s h) := by
  simp only [auditCupDifferential]
  rw [audit_cup_output D s h hf,audit_cup_internal D s f h]
  simp only [auditTensorCup,LinearMap.add_comp,LinearMap.sub_comp,LinearMap.smul_comp,
    convShift,LinearMap.comp_assoc,signOp_add,show 1+s=s+1 by omega,
    convAddL,convAddR,convSubL,convSubR,convSmulL,convSmulR,convAssoc,
    smul_add,smul_sub,smul_smul,koszulSign_add,mul_assoc,sign_square,mul_one]
  abel

private theorem listMem {W : Type*} [AddCommGroup W] [Module k W] {U : Submodule k W}
    {xs : List W} (h : ∀ x ∈ xs, x ∈ U) : xs.sum ∈ U := by
  induction xs with
  | nil => exact U.zero_mem
  | cons x xs ih =>
    exact U.add_mem (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem audit_tensor_cup_weight {p q : ℤ} {f h : Co k A}
    (hf : Ordered.Weight g p f) (hh : Ordered.Weight g q h) :
    Ordered.Weight g (p+q+1) (auditTensorCup D (q+1) f h) := by
  intro w
  let U := Finsupp.supported k k {a : A | g a = degree g w+(p+q+1)}
  apply (Finsupp.mem_supported k _).mp
  change HHBarMap.conv D.mul (f.comp (K (q+1))) h (word w) ∈ U
  rw [HHBarMap.conv_word]
  apply listMem
  intro a ha
  obtain ⟨⟨v,u⟩,hv,rfl⟩ := List.mem_map.mp ha
  apply (Finsupp.mem_supported k _).mpr
  change Grade g (degree g w+(p+q+1))
    (D.mul (f (K (q+1) (word v))) (h (word u)))
  rw [signOp_word,map_smul f]
  have e : (degree g v+p)+(degree g u+q)+1=degree g w+(p+q+1) := by
    rw [← mem_splits.mp hv,degree_append]
    omega
  exact e ▸ (graded_mul D
    (show Grade g (degree g v+p) (eps ((q+1)*degree g v) • f (word v)) from
      fun i hi => hf v i (Finsupp.support_smul hi)) (hh u))

/-- Same identity with the pre-existing Ordered.defect on the same
coderivation-symbol complex. No cohomology model is constructed here. -/
theorem audit_ordered_defect_cup {p q : ℤ} {f h : Co k A}
    (hf : Ordered.Weight g p f) (hh : Ordered.Weight g q h) :
    Ordered.defect D (p+q+1) (auditTensorCup D (q+1) f h) =
      auditTensorCup D (q+1) (Ordered.defect D p f) h +
        eps (p+1) • auditTensorCup D (q+1+1) f (Ordered.defect D q h) := by
  have H := audit_raw_cup_leibniz D (r:=p+1) (q+1) h
    (show Ordered.Weight g (p+1-1) f by simpa only [add_sub_cancel_right] using hf)
  rw [show p+1+(q+1)=(p+q+1)+1 by omega,
    audit_cup_diff_eq_neg_defect D (audit_tensor_cup_weight D hf hh),
    audit_cup_diff_eq_neg_defect D hf,audit_cup_diff_eq_neg_defect D hh] at H
  simp only [auditTensorCup,LinearMap.neg_comp,convNegL,convNegR,smul_neg,← neg_add] at H ⊢
  exact neg_inj.mp H

#print axioms audit_theta_weight
#print axioms audit_cup_diff_eq_neg_defect
#print axioms audit_cup_internal
#print axioms audit_cup_output
#print axioms audit_cup_shared_cut
#print axioms audit_raw_cup_leibniz
#print axioms audit_tensor_cup_weight
#print axioms audit_ordered_defect_cup
end HigherReconstruction.Characteristic.DiagonalBar.NativeCup
end
