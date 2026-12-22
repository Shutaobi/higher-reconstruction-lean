import HigherReconstruction.PeifferClear
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! # Free localizations force scalar identities to factor through free modules

No torsion-freeness of G is needed. Start from a basis on the localization,
clear its coordinate functionals, lift the vectors, then clear the residual
discrepancy before leaving the localization. All multipliers lie in S.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u v
variable {T G H Y : Type u} [CommRing T] [AddCommGroup G] [Module T G]
  [AddCommGroup H] [Module T H] [AddCommGroup Y] [Module T Y]
  (S : Submonoid T)

theorem uniform_lifts {ι : Type u} [Fintype ι] (v : ι → Y) (i : G →ₗ[T] Y)
    [IsLocalizedModule S i] :
    ∃ (a : S) (w : ι → G), ∀ j, i (w j) = (a:T) • v j := by
  let V := LinearMap.range i
  have h : ∀ j, ∃ s : S, (s:T) • v j ∈ V := by
    intro j
    obtain ⟨⟨x,a⟩,e⟩ := IsLocalizedModule.surj S i (v j)
    exact ⟨a,x,e.symm⟩
  obtain ⟨a,ha⟩ := uniform_finite S Finset.univ (fun c j => c • v j ∈ V)
    (fun c d j hc => by dsimp only; rw [mul_smul]; exact V.smul_mem d hc) h
  exact ⟨a,fun j => Classical.choose (ha j (Finset.mem_univ _)),
    fun j => Classical.choose_spec (ha j (Finset.mem_univ _))⟩

theorem uniform_maps {ι : Type u} [Fintype ι] [Module.Finite T G]
    (v : ι → G →ₗ[T] Y) (i : H →ₗ[T] Y)
    [IsLocalizedModule S i] (inj : Function.Injective i) :
    ∃ (a : S) (w : ι → G →ₗ[T] H), ∀ j x, i (w j x) = (a:T) • v j x := by
  let P : T → ι → Prop := fun c j => ∃ f : G →ₗ[T] H, ∀ x, i (f x) = c • v j x
  have stable : ∀ a b j, P a j → P (b*a) j := by
    rintro a b j ⟨f,hf⟩
    refine ⟨b • f,fun x => ?_⟩
    rw [LinearMap.smul_apply,map_smul,hf,mul_smul]
  obtain ⟨a,ha⟩ := uniform_finite S Finset.univ P stable (fun j => clear S (v j) i inj)
  exact ⟨a,fun j => Classical.choose (ha j (Finset.mem_univ _)),
    fun j => Classical.choose_spec (ha j (Finset.mem_univ _))⟩

def Factors (T G : Type u) [CommRing T] [AddCommGroup G] [Module T G] (a : T) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (f : ι → G →ₗ[T] T) (w : ι → G),
    ∀ x, ∑ j, f j x • w j = a • x

variable (D : Type u) [CommRing D] [Algebra T D] [IsLocalization S D]
  [Module D Y] [IsScalarTower T D Y] (i : G →ₗ[T] Y) [IsLocalizedModule S i]
  [Module.Finite T G]

include S i
theorem finite_localized : Module.Finite D Y := by
  obtain ⟨v,hv,h⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R:=T) (M:=G))
  exact ⟨Submodule.fg_def.mpr ⟨i '' v,hv.image i,span_eq_top_of_isLocalizedModule D S i h⟩⟩

set_option maxHeartbeats 400000 in
theorem free_factor [Module.Free D Y] (inj : Function.Injective (algebraMap T D)) :
    ∃ a : S, Factors T G (a:T) := by
  letI := finite_localized S D i
  let b := Module.Free.chooseBasis D Y
  obtain ⟨c,f,hf⟩ := uniform_maps S
    (fun j => ((b.coord j).restrictScalars T).comp i) (Algebra.linearMap T D) inj
  obtain ⟨a,w,hw⟩ := uniform_lifts S b i
  let g : G →ₗ[T] G := ∑ j, (f j).smulRight (w j)
  have eval : ∀ x, g x = ∑ j, f j x • w j := fun x => by
    simp only [g,LinearMap.sum_apply,LinearMap.smulRight_apply]
  have h : ∀ x, i (g x) = i ((((c:T)*(a:T)) • LinearMap.id : G →ₗ[T] G) x) := by
    intro x
    rw [eval,map_sum,LinearMap.smul_apply,LinearMap.id_apply,map_smul,mul_smul]
    calc
      _ = ∑ j, (c:T) • (a:T) • (b.repr (i x) j • b j) := by
        apply Finset.sum_congr rfl
        intro j _
        have e : algebraMap T D (f j x) = (c:T) • b.repr (i x) j := hf j x
        rw [map_smul,hw,← IsScalarTower.algebraMap_smul D (f j x),e,
          smul_assoc,smul_comm (b.repr (i x) j) (a:T)]
      _ = _ := by rw [← Finset.smul_sum,← Finset.smul_sum,b.sum_repr]
  obtain ⟨s,hs⟩ := uniform_zero S _ _ i h
  refine ⟨s*(c*a),Module.Free.ChooseBasisIndex D Y,inferInstance,f,fun j => (s:T) • w j,fun x => ?_⟩
  simp only [Submonoid.coe_mul, mul_smul]
  rw [← mul_smul (c:T) (a:T)]
  change _ = (s:T) • ((((c:T)*(a:T)) • LinearMap.id : G →ₗ[T] G) x)
  rw [← hs,eval,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

#print axioms free_factor
end HigherReconstruction.FiniteQuotient

