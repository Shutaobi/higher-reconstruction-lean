import HigherReconstruction.D5GeoNormalizer
import HigherReconstruction.D5GeoOrbit
import HigherReconstruction.PaperJoins.Sec081FiniteD5RootNormalizerSignedPermutation

/-! Reuse the genuinely selected native GL normalizer theorem
(D5GeoNormalizer, normalizer) rather than introducing a second
reflection classification. The old theorem's signed coordinates
are read on the actual five basis vectors, including the omitted
off-axis entries. Its scalars in C are proved to be literal ±1.
This is an independent internal proof of the same signed normal
form, on exactly the linear automorphism of the Weyl quotient. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.KMActualCartan81
open HigherReconstruction.D5Contact.Formal.Geometry
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 550000

/-- The actual basis matrix of the ordinary linear lift. -/
def actualD5NativeLinearLiftMatrix81 (L : Weyl.GL ℂ) : Fin 5 → Fin 5 → ℂ :=
  fun i j=>L (Weyl.basis j) i

private theorem actualD5FieldSignInteger81 (z : ℂ) (h : z^2=1) :
    ∃ e : ℤ,(e=1∨e= -1) ∧ z=(e:ℂ) := by
  have hh : (z-1)*(z+1)=0 := by
    calc
      _ = z^2-1 := by ring
      _ = 0 := by rw [h]; ring
  rcases mul_eq_zero.mp hh with h₁|h₂
  · exact ⟨1,Or.inl rfl,by simpa using sub_eq_zero.mp h₁⟩
  · have hz : z= -1 := by
      calc
        _ = (z+1)-1 := by ring
        _ = -1 := by rw [h₂]; ring
    exact ⟨-1,Or.inr rfl,by simpa using hz⟩

/-- Exact signed scalar result on the actual native linear basis
matrix. The normalizer premise is the KLM/Sch lift, not a diagonal
matrix or root-line assertion. -/
theorem actualD5NativeLinearNormalizerSignedMatrix81
    (L : Weyl.GL ℂ) (h : Weyl.Normalizes L) :
    ∃ (c : ℂ) (p : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ), c≠0 ∧
      (∀ j,e j=1∨e j= -1) ∧
      ∀ i j,actualD5NativeLinearLiftMatrix81 L i j=c*(if i=p j then (e j:ℂ) else 0) := by
  obtain ⟨c,p,ε,hc,hε,hL⟩ := Weyl.normalizer h
  choose e he he' using fun j=>actualD5FieldSignInteger81 (ε j) (hε j)
  refine ⟨c,p,e,hc,he,?_⟩
  intro i j
  have hread := hL (Weyl.basis j) (p.symm i)
  rw [p.apply_symm_apply] at hread
  change L (Weyl.basis j) i=_
  rw [hread]
  by_cases hij : i=p j
  · have hk : p.symm i=j := by rw [hij,p.symm_apply_apply]
    rw [hk,he' j,if_pos hij]
    simp [Weyl.basis]
  · have hk : p.symm i≠j := fun g=>hij ((p.apply_symm_apply i).symm.trans (congrArg p g))
    simp [Weyl.basis,hk,hij]

/-- The actual quotient-lift equation also computes the normalizer
premise by the old independent orbit-fibre theorem. No hypothesis
about Gram, root lines or signed columns is needed. -/
theorem actualD5NativeQuotientLiftSignedMatrix81
    {B : Type*} (Q : Weyl.QuotientMap ℂ B) (ρ : B ≃ B) (L : Weyl.GL ℂ)
    (h : ∀ v,Q.proj (L v)=ρ (Q.proj v)) :
    ∃ (c : ℂ) (p : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ), c≠0 ∧
      (∀ j,e j=1∨e j= -1) ∧
      ∀ i j,actualD5NativeLinearLiftMatrix81 L i j=c*(if i=p j then (e j:ℂ) else 0) :=
  actualD5NativeLinearNormalizerSignedMatrix81 L (Q.lift_normalizes ρ L h)

#print axioms actualD5NativeLinearNormalizerSignedMatrix81
#print axioms actualD5NativeQuotientLiftSignedMatrix81
end HigherReconstruction.D5ActualAffine.KMActualCartan81
end
