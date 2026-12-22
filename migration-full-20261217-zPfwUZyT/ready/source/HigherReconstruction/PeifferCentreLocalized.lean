import HigherReconstruction.PeifferCentreAny
import Mathlib.RingTheory.Localization.BaseChange

/-! # Principal localizations under change of scalar ring

For B → Z and x ∈ B, g ∈ Z with radical (xZ) = radical (g),
an actual g-localization of any Z-module is an actual x-localization
of its underlying B-module. The denominators can be zero divisors. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series

variable {B Z A D : Type*} [CommRing B] [CommRing Z] [Algebra B Z]
  [AddCommGroup A] [Module B A] [Module Z A] [IsScalarTower B Z A]
  [AddCommGroup D] [Module B D] [Module Z D] [IsScalarTower B Z D]

private theorem scale {x : B} {g v : Z} {b : ℕ} (hv : (algebraMap B Z x)^b = g*v)
    {E : Type*} [AddCommGroup E] [Module B E] [Module Z E]
    [IsScalarTower B Z E] (n : ℕ) (e : E) :
    x ^ (b*n) • e = v ^ n • (g ^ n • e) := by
  rw [← IsScalarTower.algebraMap_smul Z, map_pow, pow_mul, hv, mul_pow, mul_comm,
    mul_smul]

theorem cofinal_localization (x : B) (g : Z)
    (h : (Ideal.span {algebraMap B Z x}).radical = (Ideal.span {g}).radical)
    (f : A →ₗ[Z] D) [IsLocalizedModule (Submonoid.powers g) f] :
    IsLocalizedModule (Submonoid.powers x) (f.restrictScalars B) := by
  have hg : g ∈ (Ideal.span {algebraMap B Z x}).radical :=
    h.symm ▸ Ideal.le_radical (Ideal.subset_span (Set.mem_singleton g))
  have hx : algebraMap B Z x ∈ (Ideal.span {g}).radical :=
    h ▸ Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨a,ha⟩ := hg
  obtain ⟨b,hb⟩ := hx
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hb
  constructor
  · rintro ⟨_,n,rfl⟩
    have z := IsLocalizedModule.map_units f
      (⟨_, a, rfl⟩ : Submonoid.powers g)
    change IsUnit (algebraMap Z (Module.End Z D) (g ^ a)) at z
    rw [hu,map_mul,(Algebra.commute_algebraMap_left _ _).isUnit_mul_iff] at z
    change IsUnit (algebraMap B (Module.End B D) (x ^ n))
    rw [map_pow]
    apply IsUnit.pow
    rw [Module.End.isUnit_iff]
    have e := (Module.End.isUnit_iff _).mp z.1
    change Function.Bijective (fun y : D => algebraMap B Z x • y) at e
    change Function.Bijective (fun y : D => x • y)
    simpa only [IsScalarTower.algebraMap_smul] using e
  · intro z
    obtain ⟨⟨y,⟨_,n,rfl⟩⟩,eq⟩ := IsLocalizedModule.surj (Submonoid.powers g) f z
    change g ^ n • z = f y at eq
    refine ⟨⟨v ^ n • y, ⟨_, b*n, rfl⟩⟩, ?_⟩
    change x ^ (b*n) • z = f (v ^ n • y)
    rw [scale hv, eq, map_smul]
  · intro y y' e
    obtain ⟨⟨_,n,rfl⟩,eq⟩ := IsLocalizedModule.exists_of_eq
      (S:=Submonoid.powers g) (f:=f) e
    change g ^ n • y = g ^ n • y' at eq
    refine ⟨⟨_, b*n, rfl⟩, ?_⟩
    change x ^ (b*n) • y = x ^ (b*n) • y'
    rw [scale hv, scale hv, eq]

#print axioms cofinal_localization
end HigherReconstruction.ResidueDual.Series

