import HigherReconstruction.PaperJoins.Sec051SameResolutionCofiniteGammaH1
set_option autoImplicit false
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead

-- Explicit power-divisibility proof, no cancellability or regularity.
theorem principalRadicalLeOfPowerMultiple51 {W : Type*} [CommRing W]
    (a b : W) (m : ℕ) (c : W) (hc : a^m = b*c) :
    (Ideal.span ({a} : Set W)).radical ≤ (Ideal.span ({b} : Set W)).radical := by
  intro x hx
  obtain ⟨n,hn⟩ := hx
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton'.mp hn
  refine ⟨n*m,Ideal.mem_span_singleton'.mpr ⟨q^m*c,?_⟩⟩
  calc
    (q^m*c)*b = q^m*(b*c) := by ac_rfl
    _ = q^m*(a^m) := by rw [hc]
    _ = (q*a)^m := by rw [mul_pow]
    _ = (x^n)^m := by rw [hq]
    _ = x^(n*m) := (pow_mul _ _ _).symm

theorem principalRadicalEqOfMutualPowerMultiples51 {W : Type*} [CommRing W]
    (a b : W) (m n : ℕ) (c d : W) (hc : a^m = b*c) (hd : b^n = a*d) :
    (Ideal.span ({a} : Set W)).radical = (Ideal.span ({b} : Set W)).radical :=
  le_antisymm (principalRadicalLeOfPowerMultiple51 a b m c hc)
    (principalRadicalLeOfPowerMultiple51 b a n d hd)

-- Equality of radicals of principal ideals is preserved by applying
-- any ordinary homomorphism, as witnessed by mutual powers.
theorem principalRadicalImageEq51 {Z W : Type*} [CommRing Z] [CommRing W]
    (α : Z →+* W) (t g : Z)
    (htg : (Ideal.span ({t} : Set Z)).radical = (Ideal.span ({g} : Set Z)).radical) :
    (Ideal.span ({α t} : Set W)).radical = (Ideal.span ({α g} : Set W)).radical := by
  have ht : t ∈ (Ideal.span ({g} : Set Z)).radical :=
    htg ▸ (Ideal.le_radical (Ideal.mem_span_singleton_self t))
  have hg : g ∈ (Ideal.span ({t} : Set Z)).radical :=
    htg.symm ▸ (Ideal.le_radical (Ideal.mem_span_singleton_self g))
  obtain ⟨m,hm⟩ := ht
  obtain ⟨n,hn⟩ := hg
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp hm
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton'.mp hn
  have htc : (α t)^m = α g * α c := by
    simpa only [map_mul,map_pow,mul_comm] using (congrArg α hc).symm
  have hgd : (α g)^n = α t * α d := by
    simpa only [map_mul,map_pow,mul_comm] using (congrArg α hd).symm
  exact principalRadicalEqOfMutualPowerMultiples51 (α t) (α g) m n (α c) (α d) htc hgd

-- The actual target generator s and the literal image of ANY source
-- cofinite g define the identical torsion subcomplex. Both cofinal
-- clearances come from the original given phi and its specified inverse.
theorem originalPhiImageOfChangedGeneratorRadical51 {Z W : Type*} [CommRing Z] [CommRing W]
    (α : Z ≃+* W) (t g : Z) (s : W)
    (htg : (Ideal.span ({t} : Set Z)).radical = (Ideal.span ({g} : Set Z)).radical)
    (m n : ℕ) (c : W) (d : Z)
    (hc : s^m = α t * c) (hd : t^n = α.symm s * d) :
    (Ideal.span ({s} : Set W)).radical = (Ideal.span ({α g} : Set W)).radical := by
  have hback : (α t)^n = s * α d := by
    simpa only [map_pow,map_mul,RingEquiv.apply_symm_apply] using congrArg α hd
  exact (principalRadicalEqOfMutualPowerMultiples51 s (α t) m n c (α d) hc hback).trans
    (principalRadicalImageEq51 α.toRingHom t g htg)

#print axioms principalRadicalLeOfPowerMultiple51
#print axioms principalRadicalImageEq51
#print axioms originalPhiImageOfChangedGeneratorRadical51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
