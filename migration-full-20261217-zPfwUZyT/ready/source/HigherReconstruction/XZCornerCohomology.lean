import HigherReconstruction.XZCornerMatrix

/-!
# The exterior algebra with one Laurent period models End(L)

The product of representatives is computed as actual matrix composition.
Every homogeneous cycle has a unique scalar coefficient modulo actual
boundaries in the preceding integer degree. No formality theorem is assumed.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.XZ
universe u
variable {R : Type u} [CommRing R] {k : Type u} [Field k]
variable {x z y : R}

def residual (ρ : Residue k x z y) (j : ℤ) (v : Blocks R) : k :=
  if j%2=0 then ρ.out v.1.1 else ρ.out v.2.1

def normal (ρ : Residue k x z y) (j : ℤ) (a : k) : Blocks R :=
  if j%2=0 then ((ρ.inc a,0,0,0),0) else (0,(ρ.inc a,0,0,0))

theorem residual_normal (ρ : Residue k x z y) (j : ℤ) (a : k) :
    residual ρ j (normal ρ j a) = a := by
  by_cases h : j%2=0 <;> simp [residual,normal,h,ρ.section_eq]

theorem normal_cycle (ρ : Residue k x z y) (j : ℤ) (a : k) :
    splitD x z y j (normal ρ j a) = 0 := by
  by_cases h : j%2=0 <;> simp [normal,splitD,h,ke,ko,Prod.ext_iff]

theorem prev (j : ℤ) : (j-1)%2=0 ↔ ¬ j%2=0 := by omega

theorem split_exact (hr : Regular x z y) (ρ : Residue k x z y) (j : ℤ) (v : Blocks R) :
    splitD x z y j v = 0 ∧ residual ρ j v = 0 ↔ ∃ w, splitD x z y (j-1) w = v := by
  by_cases h : j%2=0
  · constructor
    · rintro ⟨hv,ha⟩
      rw [splitD,if_pos h] at hv
      rw [residual,if_pos h] at ha
      obtain ⟨p,hp⟩ := (ke_exact hr ρ (v := v.1)).mp ⟨congrArg Prod.fst hv,ha⟩
      obtain ⟨q,hq⟩ := (ko_exact hr (v := v.2)).mp (congrArg Prod.snd hv)
      exact ⟨(p,q),by simp [splitD,prev,h,hp,hq]⟩
    · rintro ⟨w,rfl⟩
      refine ⟨by simpa using splitD_sq x z y (j-1) w,?_⟩
      simp only [residual,splitD,prev,h,not_true_eq_false,if_true,if_false]
      exact ((ke_exact hr ρ).mpr ⟨w.1,rfl⟩).2
  · constructor
    · rintro ⟨hv,ha⟩
      rw [splitD,if_neg h] at hv
      rw [residual,if_neg h] at ha
      obtain ⟨p,hp⟩ := (ko_exact hr (v := v.1)).mp (congrArg Prod.fst hv)
      obtain ⟨q,hq⟩ := (ke_exact hr ρ (v := v.2)).mp ⟨congrArg Prod.snd hv,ha⟩
      exact ⟨(p,q),by simp [splitD,prev,h,hp,hq]⟩
    · rintro ⟨w,rfl⟩
      refine ⟨by simpa using splitD_sq x z y (j-1) w,?_⟩
      simp only [residual,splitD,prev,h,not_false_eq_true,if_true,if_false]
      exact ((ke_exact hr ρ).mpr ⟨w.2,rfl⟩).2

def rep (ρ : Residue k x z y) (j : ℤ) (a : k) : Blocks R := form j (normal ρ j a)
def out (ρ : Residue k x z y) (j : ℤ) (M : Blocks R) : k := residual ρ j (readForm j M)

theorem rep_form (ρ : Residue k x z y) (j : ℤ) (a : k) : rep ρ j a =
    if j%2=0 then (scalarM (ρ.inc a),scalarM (ρ.inc a))
    else ((0,-ρ.inc a,0,0),(0,ρ.inc a,0,0)) := by
  by_cases h : j%2=0 <;> simp [rep,form,normal,h,evenForm,oddForm,scalarM]

theorem out_form (ρ : Residue k x z y) (j : ℤ) (M : Blocks R) :
    out ρ j M = if j%2=0 then ρ.out M.1.1 else ρ.out M.2.2.1 := by
  by_cases h : j%2=0 <;> simp [out,residual,readForm,h,readEven,readOdd]

theorem out_add (ρ : Residue k x z y) (j : ℤ) (M N : Blocks R) :
    out ρ j (M+N) = out ρ j M + out ρ j N := by
  by_cases h : j%2=0 <;> simp [out_form,h]

theorem out_sub (ρ : Residue k x z y) (j : ℤ) (M N : Blocks R) :
    out ρ j (M-N) = out ρ j M - out ρ j N := by
  by_cases h : j%2=0 <;> simp [out_form,h]

@[simp] theorem out_rep (ρ : Residue k x z y) (j : ℤ) (a : k) :
    out ρ j (rep ρ j a) = a := by rw [out,rep,read_form,residual_normal]

@[simp] theorem rep_cycle (ρ : Residue k x z y) (j : ℤ) (a : k) :
    internalD x z y j (rep ρ j a) = 0 := by rw [rep,form_D,normal_cycle,form_zero]

theorem internal_sub (x z y : R) (j : ℤ) (M N : Blocks R) :
    internalD x z y j (M-N) = internalD x z y j M - internalD x z y j N := by
  by_cases h : j%2=0 <;> simp [internalD,prod,mulM,h,Prod.ext_iff] <;>
    repeat' first | constructor | ring

theorem corner_exact (hr : Regular x z y) (ρ : Residue k x z y) (j : ℤ) (M : Blocks R) :
    internalD x z y j M = 0 ∧ out ρ j M = 0 ↔ ∃ N, internalD x z y (j-1) N = M := by
  constructor
  · rintro ⟨hm,ha⟩
    have hs : splitD x z y j (readForm j M) = 0 := by
      apply form_injective (j+1); rw [← form_D,form_read,hm,form_zero]
    obtain ⟨w,hw⟩ := (split_exact hr ρ j (readForm j M)).mp ⟨hs,ha⟩
    exact ⟨form (j-1) w, by rw [form_D,sub_add_cancel,hw,form_read]⟩
  · rintro ⟨N,rfl⟩
    refine ⟨by simpa using internalD_sq x z y (j-1) N,?_⟩
    rw [out,← form_read (j-1) N,form_D,sub_add_cancel,read_form]
    exact ((split_exact hr ρ j _).mpr ⟨_,rfl⟩).2

theorem unique_rep (hr : Regular x z y) (ρ : Residue k x z y) (j : ℤ)
    (M : Blocks R) (hm : internalD x z y j M = 0) :
    ∃! a : k, ∃ N, M = rep ρ j a + internalD x z y (j-1) N := by
  refine ⟨out ρ j M,?_,?_⟩
  · have hx : internalD x z y j (M-rep ρ j (out ρ j M)) = 0 := by
      rw [internal_sub,hm,rep_cycle,sub_zero]
    have hz : out ρ j (M-rep ρ j (out ρ j M)) = 0 := by rw [out_sub,out_rep,sub_self]
    obtain ⟨N,hN⟩ := (corner_exact hr ρ j _).mp ⟨hx,hz⟩
    exact ⟨N,by rw [hN,add_sub_cancel]⟩
  · rintro a ⟨N,hN⟩
    have hm' := ((corner_exact hr ρ j _).mpr ⟨N,rfl⟩).2
    rw [hN,out_add,out_rep,hm',add_zero]

/-- Product in A^i × A^j, where A^{2r}=k u^r and A^{2r+1}=k u^r e. -/
def gradedMul (i j : ℤ) (a b : k) : k := if i%2=0 ∨ j%2=0 then a*b else 0

theorem sum_parity (i j : ℤ) : (i+j)%2=0 ↔ (i%2=0 ↔ j%2=0) := by omega

theorem rep_product (ρ : Residue k x z y) (i j : ℤ) (a b : k) :
    prod j (rep ρ i a) (rep ρ j b) = rep ρ (i+j) (gradedMul i j a b) := by
  by_cases hi : i%2=0 <;> by_cases hj : j%2=0 <;>
    simp [prod,mulM,rep_form,scalarM,gradedMul,sum_parity,hi,hj]

theorem rep_add (ρ : Residue k x z y) (j : ℤ) (a b : k) :
    rep ρ j (a+b) = rep ρ j a + rep ρ j b := by
  by_cases h : j%2=0 <;> simp [rep_form,scalarM,h,add_comm]

theorem xz_unique (k : Type u) [Field k] (j : ℤ) (M : Blocks (R3 k))
    (hm : internalD (X₁ k) (X₂ k) (X₃ k) j M = 0) :
    ∃! a : k, ∃ N, M = rep (xyz_residue k) j a +
      internalD (X₁ k) (X₂ k) (X₃ k) (j-1) N :=
  unique_rep (xyz_regular k) (xyz_residue k) j M hm

#print axioms corner_exact
#print axioms rep_cycle
#print axioms rep_product
#print axioms xz_unique
end HigherReconstruction.AbsoluteFixture.XZ
