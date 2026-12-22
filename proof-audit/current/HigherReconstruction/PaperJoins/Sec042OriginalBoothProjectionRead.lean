import HigherReconstruction.PeifferExactImage
import HigherReconstruction.HHPeriodSummand
import HigherReconstruction.HHPeriodConjugate

noncomputable section
namespace HigherReconstruction.FiniteQuotient.ExactImage
open HigherReconstruction.Periodic
universe u v
attribute [local instance] Cat.finite_prod

/-- The marked comparison, including what it does to each original
endomorphism; the existence of an unmarked isomorphism alone is not used. -/
theorem originalBoothProjectionRead42 {T : Type u} [CommRing T]
    {O : Type v} {D : Cat.{u} O}
    {Γ : ∀ (N : Type u) [AddCommGroup N] [Module T N] [Module.Finite T N], O}
    (F : ExactImage T D Γ) (z : D.IsZero (Γ T))
    (M : Type u) [AddCommGroup M] [Module T M] [Module.Finite T M] :
    ∃ e : D.Iso (Γ (T × M)) (Γ M) 0,
      e.hom = F.map (LinearMap.snd T T M) ∧ e.inv = F.map (LinearMap.inr T T M) ∧
      ∀ a : Module.End T (T × M), (e.transport 0 ⟨F.map a,F.grade a⟩).val =
        F.map ((LinearMap.snd T T M).comp (a.comp (LinearMap.inr T T M))) := by
  let q := LinearMap.fst T T M
  let j := LinearMap.inl T T M
  let p := LinearMap.snd T T M
  let i := LinearMap.inr T T M
  have dec : j.comp q + i.comp p = (LinearMap.id : Module.End T (T × M)) := by
    apply LinearMap.ext
    rintro ⟨r,m⟩
    exact Prod.ext (add_zero r) (zero_add m)
  have killed : F.map (j.comp q) = 0 := by
    rw [← F.comp, D.to_zero z (F.map q), D.zero_mul]
  have keep : F.map (i.comp p) = D.one (Γ (T × M)) := by
    have h := congrArg (fun b : Module.End T (T × M) => F.map b) dec
    change F.map (j.comp q + i.comp p) = F.map (LinearMap.id : Module.End T (T × M)) at h
    rw [map_add,killed,zero_add,F.identity] at h
    exact h
  have pi : p.comp i = (LinearMap.id : Module.End T M) := by
    apply LinearMap.ext
    intro m
    rfl
  let e : D.Iso (Γ (T × M)) (Γ M) 0 :=
    ⟨F.map p,F.map i,F.grade p,by simpa using F.grade i,
      by rw [F.comp,keep],by rw [F.comp,pi,F.identity]⟩
  refine ⟨e,rfl,rfl,?_⟩
  intro a
  change D.mul (D.mul (F.map i) (F.map a)) (F.map p) = F.map (p.comp (a.comp i))
  rw [F.comp,F.comp]

#print axioms originalBoothProjectionRead42
end HigherReconstruction.FiniteQuotient.ExactImage
end
