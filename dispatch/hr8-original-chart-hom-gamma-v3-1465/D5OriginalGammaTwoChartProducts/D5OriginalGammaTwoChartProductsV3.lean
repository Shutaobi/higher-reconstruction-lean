import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.LinearAlgebra.Prod

/-! The actual product of two localizing restriction maps localizes at the
same denominators. Both fractions and equalities use a common denominator. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {R X Y X' Y' : Type u} [CommRing R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y']
  (S : Submonoid R) (f : X →ₗ[R] X') (g : Y →ₗ[R] Y')
  [IsLocalizedModule S f] [IsLocalizedModule S g]

private def nativeTwoReadProduct : (X × Y) →ₗ[R] (X' × Y') := LinearMap.prodMap f g

theorem localized_twoChart_prod :
    IsLocalizedModule S (nativeTwoReadProduct f g) where
  map_units s := by
    have hx : Function.Bijective (fun z : X' => (s:R) • z) :=
      (Module.End.isUnit_iff (algebraMap R (Module.End R X') (s:R))).mp
        (IsLocalizedModule.map_units (S:=S) f s)
    have hy : Function.Bijective (fun z : Y' => (s:R) • z) :=
      (Module.End.isUnit_iff (algebraMap R (Module.End R Y') (s:R))).mp
        (IsLocalizedModule.map_units (S:=S) g s)
    apply (Module.End.isUnit_iff (algebraMap R (Module.End R (X' × Y')) (s:R))).mpr
    change Function.Bijective (fun z : X' × Y' => (s:R) • z)
    constructor
    · intro a b e
      exact Prod.ext (hx.1 (congrArg Prod.fst e)) (hy.1 (congrArg Prod.snd e))
    · rintro ⟨a,b⟩
      obtain ⟨x,hx'⟩ := hx.2 a
      obtain ⟨y,hy'⟩ := hy.2 b
      exact ⟨(x,y),Prod.ext hx' hy'⟩
  surj := by
    rintro ⟨a,b⟩
    obtain ⟨⟨x,s⟩,hx⟩ := IsLocalizedModule.surj S f a
    obtain ⟨⟨y,t⟩,hy⟩ := IsLocalizedModule.surj S g b
    change (s:R) • a = f x at hx
    change (t:R) • b = g y at hy
    refine ⟨⟨((t:R) • x,(s:R) • y),s*t⟩,Prod.ext ?_ ?_⟩
    · change ((s:R)*(t:R)) • a = f ((t:R) • x)
      rw [mul_comm (s:R),mul_smul,hx,map_smul]
    · change ((s:R)*(t:R)) • b = g ((s:R) • y)
      rw [mul_smul,hy,map_smul]
  exists_of_eq := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ e
    obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_iff_exists S f).mp
      (show f x = f x' from congrArg Prod.fst e)
    obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_iff_exists S g).mp
      (show g y = g y' from congrArg Prod.snd e)
    change (s:R) • x = (s:R) • x' at hs
    change (t:R) • y = (t:R) • y' at ht
    refine ⟨s*t,Prod.ext ?_ ?_⟩
    · change ((s:R)*(t:R)) • x = ((s:R)*(t:R)) • x'
      rw [mul_comm (s:R),mul_smul,mul_smul,hs]
    · change ((s:R)*(t:R)) • y = ((s:R)*(t:R)) • y'
      rw [mul_smul,mul_smul,ht]

#print axioms localized_twoChart_prod
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
