import HigherReconstruction.D5GeoHartogs
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# A map which is invertible on the two principal opens

The assumptions use the induced maps on actual localizations.
A denominator in the localization of a module and another in its
kernel may both be needed to clear one element.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry


namespace RegularPair
open LocalizedModule
variable {R P T : Type*} [CommRing R] [AddCommGroup P] [Module R P]
  [AddCommGroup T] [Module R T]

def localized (a : R) (f : P →ₗ[R] T) :=
  IsLocalizedModule.map (Submonoid.powers a)
    (mkLinearMap (Submonoid.powers a) P) (mkLinearMap (Submonoid.powers a) T) f

variable {a b : R} {f : P →ₗ[R] T}

theorem clear (ha : Function.Surjective (localized a f)) (y : T) :
    ∃ (n : ℕ) (x : P), f x = a^n • y := by
  let S := Submonoid.powers a
  let i := mkLinearMap S P
  let j := mkLinearMap S T
  obtain ⟨x,hx⟩ := ha (j y)
  obtain ⟨⟨u,s⟩,e⟩ := IsLocalizedModule.surj S i x
  change (s:R) • x = i u at e
  have he : j (f u) = j ((s:R) • y) := by
    calc
      _ = localized a f (i u) := (IsLocalizedModule.map_apply S i j f u).symm
      _ = _ := by rw [← e,map_smul,hx,map_smul]
  obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_iff_exists S j).mp he
  obtain ⟨n,hn⟩ := t.property
  dsimp only at hn
  obtain ⟨m,hm⟩ := s.property
  dsimp only at hm
  refine ⟨n+m,(t:R) • u,?_⟩
  rw [map_smul,pow_add,hn,hm,mul_smul]
  exact ht

variable [Module.IsReflexive R P] (h : RegularPair a b)
include h

theorem inject (ha : Function.Injective (localized a f)) : Function.Injective f := by
  intro x y e
  let S := Submonoid.powers a
  let i := mkLinearMap S P
  let j := mkLinearMap S T
  have eq : i x = i y := by
    apply ha
    exact (IsLocalizedModule.map_apply S i j f x).trans
      ((congrArg j e).trans (IsLocalizedModule.map_apply S i j f y).symm)
  obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_iff_exists S i).mp eq
  obtain ⟨n,hn⟩ := t.property
  dsimp only at hn
  apply h.smul_cancel n
  change a^n • x = a^n • y
  rw [hn]
  exact ht

theorem extend (ha : Function.Bijective (localized a f))
    (hb : Function.Surjective (localized b f))
    (nt : ∀ n : ℕ, Function.Injective (fun x : T => a^n • x)) :
    Function.Bijective f := by
  have inj := h.inject ha.1
  refine ⟨inj,fun y => ?_⟩
  obtain ⟨m,u,hu⟩ := clear ha.2 y
  obtain ⟨n,v,hv⟩ := clear hb y
  have he : b^n • u = a^m • v := by
    apply inj
    rw [map_smul,map_smul,hu,hv,smul_comm]
  obtain ⟨z,hz⟩ := h.fill m n u v he
  refine ⟨z,nt m ?_⟩
  change a^m • f z = a^m • y
  rw [← map_smul,← hz,hu]

end RegularPair

end HigherReconstruction.D5Contact.Formal.Geometry
