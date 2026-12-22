import HigherReconstruction.PeifferNodeGenerators

/-! # Each chart is a polynomial algebra, and O(1) has the two global generators -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u
variable (k : Type u) [Field k]

abbrev Affine := AddMonoidAlgebra k Poly

def ui : Poly →+ Weight where
  toFun p := (p.1,p.2.1,p.2.2)
  map_zero' := by simp
  map_add' := by intros;simp

def wi : Poly →+ Weight where
  toFun p := (p.1,p.2.1,2*(p.2.1:ℤ)-p.2.2)
  map_zero' := by simp
  map_add' := by intros;simp;omega

theorem ui_inj : Function.Injective ui := by
  rintro ⟨l,m,i⟩ ⟨l',m',i'⟩ h
  simpa [ui] using h

theorem wi_inj : Function.Injective wi := by
  rintro ⟨l,m,i⟩ ⟨l',m',i'⟩ h
  simp [wi] at h
  simp only [Prod.mk.injEq]
  omega

theorem image_ui : Set.range ui = left := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact Int.natCast_nonneg _
  · intro hp
    change 0 ≤ p.2.2 at hp
    refine ⟨(p.1,p.2.1,p.2.2.toNat),?_⟩
    simp [ui,hp]

theorem image_wi : Set.range wi = right 0 := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    simp [wi,right]
  · intro hp
    change p.2.2 ≤ 2*(p.2.1:ℤ)+0 at hp
    refine ⟨(p.1,p.2.1,(2*(p.2.1:ℤ)-p.2.2).toNat),?_⟩
    change (p.1,p.2.1,2*(p.2.1:ℤ)-(((2*(p.2.1:ℤ)-p.2.2).toNat):ℤ)) = p
    rw [Int.toNat_of_nonneg (by omega),sub_sub_cancel]
  
def chartHom (f : Poly →+ Weight) : Affine k →ₐ[k] Laurent k :=
  AddMonoidAlgebra.mapDomainAlgHom k k f

theorem chart_range (f : Poly →+ Weight) (z : Laurent k) :
    z ∈ (chartHom k f).range ↔ (z : Weight →₀ k) ∈ Finsupp.supported k k (Set.range f) := by
  have h := Finsupp.lmapDomain_supported k k f Set.univ
  rw [Finsupp.supported_univ,Set.image_univ,Submodule.map_top] at h
  rw [←h]
  rfl

def u_iso : Affine k ≃ₐ[k] chartU k := by
  have h : (chartHom k ui).range = chartU k := by
    ext z
    rw [chart_range,image_ui]
    rfl
  rw [←h]
  exact AlgEquiv.ofInjective _ (Finsupp.mapDomain_injective ui_inj)

def w_iso : Affine k ≃ₐ[k] chartW k := by
  have h : (chartHom k wi).range = chartW k := by
    ext z
    rw [chart_range,image_wi]
    rfl
  rw [←h]
  exact AlgEquiv.ofInjective _ (Finsupp.mapDomain_injective wi_inj)

def step (p : Weight) : Weight := (0,0,1)+p
def shift := Finsupp.lmapDomain k k step

theorem shift_mul (f : Overlap k) : shift k f = mul k (Finsupp.single (0,0,1) 1) f := by
  induction f using Finsupp.induction with
  | zero => rw [map_zero,map_zero]
  | single_add p c g _ _ ih =>
    rw [map_add,map_add,ih,mul_single,one_mul,shift,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    rfl

theorem two_regions :
    left ∩ right 1 = left ∩ right 0 ∪ step '' (left ∩ right 0) := by
  ext p
  constructor
  · intro hp
    change 0 ≤ p.2.2 ∧ p.2.2 ≤ 2*(p.2.1:ℤ)+1 at hp
    by_cases h : p.2.2 ≤ 2*(p.2.1:ℤ)
    · exact Or.inl ⟨hp.1,by change p.2.2 ≤ 2*(p.2.1:ℤ)+0;omega⟩
    · refine Or.inr ⟨(p.1,p.2.1,p.2.2-1),?_,?_⟩
      · change 0 ≤ p.2.2-1 ∧ p.2.2-1 ≤ 2*(p.2.1:ℤ)+0;omega
      · simp [step]
  · rintro (h|⟨q,h,rfl⟩)
    · simp only [left,right,Set.mem_inter_iff,Set.mem_setOf_eq] at *
      omega
    · simp only [step,left,right,Set.mem_inter_iff,Set.mem_setOf_eq,Prod.snd_add,Prod.fst_add] at *
      omega

theorem generated_line : Common k 1 = Common k 0 ⊔ (Common k 0).map (mul k (Finsupp.single (0,0,1) 1)) := by
  have h : mul k (Finsupp.single (0,0,1) 1) = shift k := LinearMap.ext fun f => (shift_mul k f).symm
  rw [h,shift,Common,Common,Finsupp.lmapDomain_supported,←Finsupp.supported_union,two_regions]

#print axioms u_iso
#print axioms w_iso
#print axioms generated_line
end HigherReconstruction.ResidueDual.Node.Cech
