import HigherReconstruction.FJDirection

/-!
# The residue splits off the reduced maximal ideal
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {S M N F G X Y Z : Type u} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]


namespace Depth
variable [IsLocalRing S] {x : S}

theorem residue_summand (hx : x ∈ maximalIdeal S) (h : x ∉ maximalIdeal S * maximalIdeal S)
    (t : Cut x (maximalIdeal S) M) :
    ∃ (i : (S ⧸ maximalIdeal S) →ₗ[S] M) (p : M →ₗ[S] (S ⧸ maximalIdeal S)),
      p.comp i = LinearMap.id := by
  obtain ⟨v,hv,hz⟩ := separate hx h
  obtain ⟨p,hp⟩ := t.descend v (fun y => by rw [t.mul];exact hz y)
  let u : maximalIdeal S := ⟨x,hx⟩
  let a := LinearMap.toSpanSingleton S M (t.p u)
  have hk : maximalIdeal S ≤ LinearMap.ker a := by
    intro r hr
    rw [LinearMap.mem_ker,LinearMap.toSpanSingleton_apply,←map_smul,t.exact_cut]
    exact ⟨⟨r,hr⟩,Subtype.ext (mul_comm x r)⟩
  let i := (maximalIdeal S).liftQ a hk
  refine ⟨i,p,LinearMap.ext (fun z => ?_)⟩
  obtain ⟨r,rfl⟩ := (maximalIdeal S).mkQ_surjective z
  change p (r • t.p u) = Ideal.Quotient.mk (maximalIdeal S) r
  rw [map_smul,hp,show v u = 1 from hv,←IsScalarTower.algebraMap_smul (S ⧸ maximalIdeal S),
    smul_eq_mul,mul_one,Ideal.Quotient.algebraMap_eq]

#print axioms residue_summand
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

