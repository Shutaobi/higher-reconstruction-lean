import HigherReconstruction.PeifferNodeOrigin
import Mathlib.RingTheory.Adjoin.FG

/-! # Every late polynomial is in the corresponding power -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u
variable (k : Type u) [Field k]


def basisElt (p : Weight) (h : p ∈ left ∩ right 0) : cone k := ⟨mon k p,cone_mon k p h⟩

theorem factor_basis {l m : ℕ} {i : ℤ} (h : (l,m,i) ∈ left ∩ right 0) :
    ∃ p q r : ℕ, p+q+r=m ∧ basisElt k (l,m,i) h =
      cS k ^ l * (cU k ^ p * cW k ^ q * cV k ^ r) := by
  change 0 ≤ i ∧ i ≤ 2*(m:ℤ)+0 at h
  obtain ⟨p,q,r,a,b⟩ : ∃ p q r : ℕ, p+q+r=m ∧ (q:ℤ)+2*(r:ℤ)=i := by
    by_cases e : i ≤ m
    · exact ⟨m-i.toNat,i.toNat,0,by omega,by omega⟩
    · exact ⟨0,(2*(m:ℤ)-i).toNat,(i-m).toNat,by omega,by omega⟩
  refine ⟨p,q,r,a,Subtype.ext ?_⟩
  change mon k (l,m,i) = (cone k).val (cS k ^ l * (cU k ^ p * cW k ^ q * cV k ^ r))
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow]
  change mon k (l,m,i) = axis k ^ l * (U k ^ p * W k ^ q * V k ^ r)
  rw [axis_pow,U_pow,W_pow,V_pow,mon_add,mon_add,mon_add]
  simp only [Prod.mk_add_mk,zero_add,add_zero,a,b]

theorem basis_power (p : Weight) (h : p ∈ left ∩ right 0) :
    basisElt k p h ∈ origin k ^ (p.1+p.2.1) := by
  rcases p with ⟨l,m,i⟩
  obtain ⟨p,q,r,a,b⟩ := factor_basis k h
  change basisElt k (l,m,i) h ∈ origin k ^ (l+m)
  rw [b,←a,pow_add,pow_add,pow_add]
  have hs : cS k ∈ origin k := Ideal.subset_span (by simp)
  have hu : cU k ∈ origin k := Ideal.subset_span (by simp)
  have hv : cV k ∈ origin k := Ideal.subset_span (by simp)
  have hw : cW k ∈ origin k := Ideal.subset_span (by simp)
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hs _)
    (Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow hu _)
      (Ideal.pow_mem_pow hw _)) (Ideal.pow_mem_pow hv _))

theorem power_lower (n : ℕ) : high k n ≤ origin k ^ n := by
  classical
  intro x hx
  have h : (x.val : Weight →₀ k) ∈ Common k 0 := (cone_section k _).mp x.property
  have g : (x.val : Weight →₀ k) ∈ Finsupp.supported k k (late n) := hx
  let t (p : Weight) : cone k := if hp : p ∈ left ∩ right 0 then
    (algebraMap k (cone k)) (x.val p) * basisElt k p hp else 0
  have e : x = ∑ p ∈ x.val.support, t p := by
    apply Subtype.ext
    change x.val = (cone k).val _
    rw [map_sum]
    refine (AddMonoidAlgebra.sum_single x.val).symm.trans ?_
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only [t]
    rw [dif_pos ((Finsupp.mem_supported k _).mp h hp),map_mul,AlgHom.commutes]
    change AddMonoidAlgebra.single p (x.val p) =
      AddMonoidAlgebra.single 0 (x.val p) * AddMonoidAlgebra.single p 1
    rw [AddMonoidAlgebra.single_mul_single,zero_add,mul_one]
  rw [e]
  apply Submodule.sum_mem
  intro p hp
  have hn : n ≤ p.1+p.2.1 := (Finsupp.mem_supported k _).mp g hp
  dsimp only [t]
  rw [dif_pos ((Finsupp.mem_supported k _).mp h hp)]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hn (basis_power k _ _))

theorem power_eq (n : ℕ) : origin k ^ n = high k n :=
  le_antisymm (power_upper k n) (power_lower k n)

theorem cone_noetherian : IsNoetherianRing (cone k) := by
  apply isNoetherianRing_of_fg
  exact Subalgebra.fg_def.mpr ⟨generators k,by simp [generators],(generated k).symm⟩

#print axioms power_eq
#print axioms cone_noetherian
end HigherReconstruction.ResidueDual.Node.Cech

