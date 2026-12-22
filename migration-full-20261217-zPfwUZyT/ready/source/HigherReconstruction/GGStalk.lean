import HigherReconstruction.D5GeoLocalize

/-!
# A module map on the actual stalk and its two denominator tests
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Zariski
open LocalizedModule
universe u
variable {R X Y : Type u} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (S : Submonoid R) (f : X →ₗ[R] Y)



def localized :=
  IsLocalizedModule.map S (mkLinearMap S X) (mkLinearMap S Y) f

theorem on_point (x : X) :
    localized S f (mkLinearMap S X x) = mkLinearMap S Y (f x) :=
  IsLocalizedModule.map_apply S _ _ f x

theorem unit_action (s : S) :
    Function.Bijective (fun x : LocalizedModule S X => (s:R) • x) :=
  (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units (mkLinearMap S X) s)

theorem test_inj :
    Function.Injective (localized S f) ↔
    ∀ x : X, f x = 0 → ∃ s : S, (s:R) • x = 0 := by
  let i := mkLinearMap S X
  let j := mkLinearMap S Y
  constructor
  · intro h x hx
    have e : i x = i 0 := h (by rw [on_point,on_point,hx,map_zero f])
    obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_iff_exists S i).mp e
    exact ⟨s,hs.trans (smul_zero _)⟩
  · intro h
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨⟨x,s⟩,he⟩ := IsLocalizedModule.surj S i z
    change (s:R) • z = i x at he
    have e : j (f x) = j 0 := by
      rw [←on_point,←he,map_smul,hz,smul_zero,map_zero]
    obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_iff_exists S j).mp e
    obtain ⟨v,hv⟩ := h ((t:R) • x) ((map_smul _ _ _).trans (ht.trans (smul_zero _)))
    apply (unit_action S s).injective
    dsimp only
    rw [he,smul_zero]
    apply (unit_action S t).injective
    apply (unit_action S v).injective
    dsimp only
    rw [←map_smul,←map_smul,hv,map_zero,smul_zero,smul_zero]

theorem test_surj :
    Function.Surjective (localized S f) ↔
    ∀ y : Y, ∃ (s : S) (x : X), f x = (s:R) • y := by
  let i := mkLinearMap S X
  let j := mkLinearMap S Y
  constructor
  · intro h y
    obtain ⟨z,hz⟩ := h (j y)
    obtain ⟨⟨x,s⟩,he⟩ := IsLocalizedModule.surj S i z
    change (s:R) • z = i x at he
    have e : j (f x) = j ((s:R) • y) := by
      rw [←on_point,←he,map_smul,hz,map_smul]
    obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_iff_exists S j).mp e
    exact ⟨t*s,(t:R) • x,by rw [map_smul,Submonoid.coe_mul,mul_smul];exact ht⟩
  · intro h z
    obtain ⟨⟨y,t⟩,he⟩ := IsLocalizedModule.surj S j z
    change (t:R) • z = j y at he
    obtain ⟨s,x,hx⟩ := h y
    obtain ⟨u,hu⟩ := (unit_action (X:=X) S (s*t)).surjective (i x)
    dsimp only at hu
    refine ⟨u,(unit_action S (s*t)).injective ?_⟩
    change ((s*t:S):R) • localized S f u = ((s*t:S):R) • z
    rw [←map_smul,hu,on_point,hx,Submonoid.coe_mul,mul_smul,he,map_smul]

#print axioms test_inj
#print axioms test_surj
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Zariski

