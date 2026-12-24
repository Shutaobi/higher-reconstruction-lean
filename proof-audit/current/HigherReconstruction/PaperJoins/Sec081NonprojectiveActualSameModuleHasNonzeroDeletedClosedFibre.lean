import HigherReconstruction.PaperJoins.Sec081OriginalOldKarArrowWordsVanishAt25FromGenuineMesh
import HigherReconstruction.PaperJoins.Sec081D5OriginalCornerNakayama
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.LinearAlgebra.Prod

/-! Nonzero *actual* deletion in End of the same finite module. If the
original structural rank-one projector became full in the reduction
modulo the maximal ideal, finite Nakayama makes it full in the original
End. Then identity factors through a projective module, contradicting
nonprojectivity of this actual module. No McKay character or centre
coordinate is supplied. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open HigherReconstruction.BalancedModel IsLocalRing
universe u
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000

variable {R K M D Q : Type u} [CommRing R] [IsLocalRing R] [Field K]
  [AddCommGroup M] [Module R M] [Ring D] [Ring Q] [Algebra K D] [Algebra K Q]

private def throughProjective81 (x : Module.End R M) : Prop :=
  ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module R N) (_ : Module.Projective R N),
    ∃ (i : M→ₗ[R] N) (p : N→ₗ[R] M), p.comp i=x

omit [IsLocalRing R] in
private theorem originalRankOneSpanFactorsProjective81
    (i : R→ₗ[R] M) (p : M→ₗ[R] R)
    {x : Module.End R M}
    (hx : x∈ Submodule.span R {z : Module.End R M | ∃ a b : Module.End R M, z=a*(i.comp p)*b}) :
    throughProjective81 x := by
  refine Submodule.span_induction (p:=fun z _ => throughProjective81 z) ?_ ?_ ?_ ?_ hx
  · rintro z ⟨a,b,rfl⟩
    exact ⟨R,_,_,inferInstance,p.comp b,a.comp i,rfl⟩
  · exact ⟨R,_,_,inferInstance,0,0,by ext m; simp⟩
  · intro x y _ _ hx hy
    obtain ⟨F,fF,mF,pF,s,t,e⟩ := hx
    obtain ⟨G,fG,mG,pG,s',t',e'⟩ := hy
    letI := fF; letI := mF; letI := pF
    letI := fG; letI := mG; letI := pG
    refine ⟨F×G,_,_,inferInstance,s.prod s',t.coprod t',?_⟩
    apply LinearMap.ext
    intro m
    change t (s m)+t' (s' m)=x m+y m
    rw [show t (s m)=x m from DFunLike.congr_fun e m,
      show t' (s' m)=y m from DFunLike.congr_fun e' m]
  · intro r x _ hx
    obtain ⟨F,fF,mF,pF,s,t,e⟩ := hx
    letI := fF; letI := mF; letI := pF
    refine ⟨F,_,_,pF,s,r•t,?_⟩
    apply LinearMap.ext
    intro m
    change r•t (s m)=r•x m
    rw [show t (s m)=x m from DFunLike.congr_fun e m]

theorem originalNonprojectiveModuleHasNonzeroActualClosedDeletion81
    [Module.Finite R (Module.End R M)]
    (i : R→ₗ[R] M) (p : M→ₗ[R] R)
    (π : Module.End R M→+*D) (surj : Function.Surjective π)
    (scalarKernel : ∀ a : Module.End R M,
      π a=0 ↔ a∈maximalIdeal R • (⊤ : Submodule R (Module.End R M)))
    (q : D→ₐ[K] Q) (cut : QuotientBy q (π (i.comp p)))
    (nonprojective : ¬ Module.Projective R M) : Nontrivial Q := by
  refine nontrivial_of_ne (0:Q) 1 (fun zeroOne => nonprojective ?_)
  let I : Submodule R (Module.End R M) :=
    Submodule.span R {z | ∃ a b : Module.End R M, z=a*(i.comp p)*b}
  have kill (z : D) : q z=0 := calc
    q z = q z*1 := (mul_one _).symm
    _ = q z*0 := congrArg (fun x : Q => q z*x) zeroOne.symm
    _ = 0 := mul_zero _
  have lift (z : D) (hz : q z=0) : ∃ a : Module.End R M, a∈I ∧ π a=z := by
    refine cut.sums (fun z => ∃ a : Module.End R M, a∈I ∧ π a=z) ?_ ?_ ?_ z hz
    · exact ⟨0,I.zero_mem,map_zero π⟩
    · intro b c
      obtain ⟨v,rfl⟩ := surj b
      obtain ⟨w,rfl⟩ := surj c
      exact ⟨v*(i.comp p)*w,Submodule.subset_span ⟨v,w,rfl⟩,by rw [map_mul,map_mul]⟩
    · intro a b ha hb
      obtain ⟨v,hv,ev⟩ := ha
      obtain ⟨w,hw,ew⟩ := hb
      exact ⟨v+w,I.add_mem hv hw,by rw [map_add,ev,ew]⟩
  let C := (Module.End R M) ⧸ I
  let μ : Module.End R M →ₗ[R] C := I.mkQ
  have mapMem (a : Module.End R M)
      (ha : a∈maximalIdeal R • (⊤ : Submodule R (Module.End R M))) :
      μ a∈maximalIdeal R • (⊤ : Submodule R C) := by
    refine Submodule.smul_induction_on
      (p := fun z => μ z∈maximalIdeal R • (⊤ : Submodule R C)) ha ?_ ?_
    · intro r hr z _
      rw [μ.map_smul]
      exact Submodule.smul_mem_smul hr (show μ z∈(⊤ : Submodule R C) from trivial)
    · intro a b ha hb
      rw [μ.map_add]
      exact (maximalIdeal R • (⊤ : Submodule R C)).add_mem ha hb
  have le : (⊤ : Submodule R C) ≤ maximalIdeal R • (⊤ : Submodule R C) := by
    intro x _
    obtain ⟨a,rfl⟩ := I.mkQ_surjective x
    obtain ⟨b,hb,eq⟩ := lift (π a) (kill _)
    have diff := (scalarKernel (a-b)).mp (by rw [map_sub,eq,sub_self])
    have bzero : μ b=0 := (Submodule.Quotient.mk_eq_zero I).mpr hb
    have eq' : μ (a-b)=μ a := by rw [map_sub,bzero,sub_zero]
    exact eq' ▸ mapMem _ diff
  letI : Module.Finite R C := Module.Finite.of_surjective μ I.mkQ_surjective
  have hfg : (⊤ : Submodule R C).FG := Module.Finite.fg_top
  obtain ⟨r,hr,hh⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
    (maximalIdeal R) (⊤ : Submodule R C) hfg le
  have hu : IsUnit (1-r) := (isUnit_or_isUnit_one_sub_self r).resolve_left hr
  have vone : μ (1 : Module.End R M)=0 := by
    apply hu.smul_bijective.1
    change (1-r) • μ (1 : Module.End R M) = (1-r) • (0:C)
    rw [sub_smul,one_smul,hh _ trivial,sub_self,smul_zero]
  have one : (1 : Module.End R M)∈I := (Submodule.Quotient.mk_eq_zero I).mp vone
  obtain ⟨F,fF,mF,pF,s,t,e⟩ := originalRankOneSpanFactorsProjective81 i p one
  letI := fF; letI := mF; letI := pF
  exact Module.Projective.of_split s t e

#print axioms originalNonprojectiveModuleHasNonzeroActualClosedDeletion81
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
end
