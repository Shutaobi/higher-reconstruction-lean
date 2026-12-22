import Mathlib.Algebra.Exact
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-! In a commutative rectangle of two actual equalizer rows, if the
middle and right vertical arrows are localizations, the left one is
as well. The left objects may be literal sheaf sections, rather
than separately constructed submodules. -/
namespace HigherReconstruction.D5ActualAffine

theorem actualEqualizer_isLocalizedModule_of_exact_rows
    {R Z Z' M M' N N' : Type*} [CommSemiring R]
    [AddCommMonoid Z] [Module R Z] [AddCommMonoid Z'] [Module R Z']
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']
    (S : Submonoid R)
    (i : Z →ₗ[R] M) (i' : Z' →ₗ[R] M') (d : M →ₗ[R] N) (d' : M' →ₗ[R] N')
    (t : Z →ₗ[R] Z') (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    (row : Function.Exact i d) (row' : Function.Exact i' d')
    (inj : Function.Injective i) (inj' : Function.Injective i')
    (readI : ∀ x, f (i x) = i' (t x))
    (readD : ∀ x, g (d x) = d' (f x))
    (mloc : IsLocalizedModule S f) (nloc : IsLocalizedModule S g) :
    IsLocalizedModule S t := by
  constructor
  · intro s
    apply (Module.End.isUnit_iff _).mpr
    have middleUnit := (Module.End.isUnit_iff _).mp (mloc.map_units s)
    have rightUnit := (Module.End.isUnit_iff _).mp (nloc.map_units s)
    constructor
    · intro x y e
      apply inj'
      apply middleUnit.1
      change (s : R) • i' x = (s : R) • i' y
      change (s : R) • x = (s : R) • y at e
      simpa only [map_smul] using congrArg (fun z : Z' => i' z) e
    · intro x
      obtain ⟨m, hm⟩ := middleUnit.2 (i' x)
      change (s : R) • m = i' x at hm
      have kill : d' m = 0 := by
        apply rightUnit.1
        change (s : R) • d' m = (s : R) • (0 : N')
        rw [← d'.map_smul, hm, row'.apply_apply_eq_zero x, smul_zero]
      obtain ⟨y, hy⟩ := (row' m).mp kill
      refine ⟨y, inj' ?_⟩
      change i' ((s : R) • y) = i' x
      rw [i'.map_smul, hy, hm]
  · intro x
    obtain ⟨⟨m, s⟩, hm⟩ := mloc.surj (i' x)
    change (s : R) • i' x = f m at hm
    have equal : g (d m) = g (0 : N) := by
      calc
        _ = d' (f m) := readD m
        _ = d' ((s : R) • i' x) := congrArg (fun z : M' => d' z) hm.symm
        _ = _ := by rw [d'.map_smul, row'.apply_apply_eq_zero x, smul_zero, map_zero]
    obtain ⟨c, hc⟩ := nloc.exists_of_eq equal
    change (c : R) • d m = (c : R) • (0 : N) at hc
    have kill : d ((c : R) • m) = 0 := by
      simpa only [map_smul, smul_zero] using hc
    obtain ⟨y, hy⟩ := (row ((c : R) • m)).mp kill
    refine ⟨(y, c * s), inj' ?_⟩
    change i' (((c : R) * (s : R)) • x) = i' (t y)
    calc
      _ = (c : R) • ((s : R) • i' x) := by simp only [map_smul, mul_smul]
      _ = (c : R) • f m := congrArg (fun v : M' => (c : R) • v) hm
      _ = f ((c : R) • m) := (f.map_smul _ _).symm
      _ = f (i y) := congrArg (fun z : M => f z) hy.symm
      _ = _ := readI y
  · intro x y e
    have ee : f (i x) = f (i y) :=
      (readI x).trans ((congrArg (fun z : Z' => i' z) e).trans (readI y).symm)
    obtain ⟨s, hs⟩ := mloc.exists_of_eq ee
    refine ⟨s, inj ?_⟩
    change (s : R) • i x = (s : R) • i y at hs
    change i ((s : R) • x) = i ((s : R) • y)
    simpa only [map_smul] using hs

#print axioms actualEqualizer_isLocalizedModule_of_exact_rows
end HigherReconstruction.D5ActualAffine
