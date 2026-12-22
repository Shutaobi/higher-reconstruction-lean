import HigherReconstruction.D5GeoCompletedChartUnitMatrix
import HigherReconstruction.D5GeoCompletedChartSectionRange
import HigherReconstruction.GGZariski
import HigherReconstruction.D5GeoDuality

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.UnitLine
open CategoryTheory Cech GenericDoubleRoot Singular Moment.Transfer
universe u v
set_option maxHeartbeats 1800000
set_option maxRecDepth 8200
set_option synthInstance.maxHeartbeats 130000

private theorem scalar_reflexive (A : Type u) [CommRing A] : Module.IsReflexive A A := by
  constructor
  constructor
  · intro x y he
    exact congrArg (fun d : Module.Dual A (Module.Dual A A) =>
      d (LinearMap.id : A →ₗ[A] A)) he
  · intro ψ
    let idA : Module.Dual A A := LinearMap.id
    refine ⟨ψ idA,LinearMap.ext fun f => ?_⟩
    have hf : f = f 1 • idA := by
      apply LinearMap.ext
      intro x
      change f x = f 1 * x
      have hx := map_smul f x (1:A)
      change f (x*1) = x*f 1 at hx
      rw [mul_one,mul_comm] at hx
      exact hx
    have he : ψ f = f 1 • ψ idA := by
      calc
        ψ f = ψ (f 1 • idA) := congrArg ψ hf
        _ = _ := map_smul ψ _ _
    change f (ψ idA) = ψ f
    calc
      f (ψ idA) = f 1 • ψ idA :=
        congrArg (fun g : Module.Dual A A => g (ψ idA)) hf
      _ = ψ f := he.symm


section Generic
variable {A : Type u} [CommRing A]
  {C : Type v} [Category.{u} C] [Preadditive C] [Linear A C]
  {L X : C} (j : L ⟶ X) (p : X ⟶ L) (h : j ≫ p = 𝟙 L)
  {Γ E : Type u} [Ring Γ] [Algebra A Γ] [Ring E] [Algebra A E]

include h in
theorem scalar_at_original (i : Γ →ₐ[A] E) (g : i.range ≃ₐ[A] End X)
    (x : i.range) (xmark : g x = p ≫ j)
    (S : Submonoid A) {n : ℕ} (k : Fin n)
    (z : i.range →ₐ[A] Matrix (Fin n) (Fin n) (Localization S))
    (hz : IsLocalizedModule S z.toLinearMap) (zmark : z x = Matrix.single k k 1) :
    Function.Bijective (Zariski.localized S (Algebra.linearMap A (End L))) := by
  let z' := z.comp g.symm.toAlgHom
  letI : IsLocalizedModule S z.toLinearMap := hz
  letI : IsLocalizedModule S z'.toLinearMap := by
    change IsLocalizedModule S (z.toLinearMap.comp g.symm.toLinearEquiv.toLinearMap)
    infer_instance
  have m : z' (lineMark j p) = Matrix.single k k 1 := by
    change z (g.symm (p ≫ j)) = _
    rw [←xmark,AlgEquiv.symm_apply_apply,zmark]
  let f : A →ₗ[A] End L := Algebra.linearMap A (End L)
  exact ⟨(Zariski.test_inj S f).mpr (unit_zero_clear j p S k z' m),
    (Zariski.test_surj S f).mpr (unit_fraction_clear j p h S k z' m)⟩

variable {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module A (N n)]
  (i : Γ →ₐ[A] E) [Module.Finite A i.range]
  {d₀ : E →ₗ[A] N 0} {d : ∀ n, N n →ₗ[A] N (n+1)}
  (ac : Augmented (M:=N) i.toLinearMap d₀ d)
  {F : Trace.Frame A E} {H : ∀ n, Trace.Frame A (N n)} {Ext : ℕ → Type*}
  (du : Trace.ProperDuality F H i.range Ext d₀ d)

include ac du h in
theorem scalar_extend_original (g : i.range ≃ₐ[A] End X)
    {y z : A} (pair : RegularPair y z)
    (hy : Function.Bijective (RegularPair.localized y (Algebra.linearMap A (End L))))
    (hz : Function.Surjective (RegularPair.localized z (Algebra.linearMap A (End L)))) :
    Function.Bijective (algebraMap A (End L)) := by
  have ac' : Augmented (M:=N) i.range.val.toLinearMap d₀ d := by
    refine ⟨fun x y eq => Subtype.ext eq,?_,ac.one,ac.higher⟩
    intro x
    rw [ac.zero]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨i.rangeRestrict u,rfl⟩
    · rintro ⟨u,rfl⟩
      exact u.property
  letI : Module.IsReflexive A i.range := Trace.global_reflexive du ac'
  let b : End L →ₗ[A] i.range := g.symm.toLinearEquiv.toLinearMap.comp (lineIn A j p)
  have bi : Function.Injective b := g.symm.injective.comp (lineIn_injective A j p h)
  have nt (m : ℕ) : Function.Injective (fun x : End L => y ^ m • x) := by
    intro x y eq
    apply bi
    apply pair.smul_cancel m
    simpa only [map_smul] using congrArg b eq
  letI : Module.IsReflexive A A := scalar_reflexive A
  exact pair.extend hy hz nt
end Generic

section D5
variable {K : Type u} [Field K] [CharZero K] (c : K)
local notation "D5R" => Local.BaseRing c
variable {C : Type v} [Category.{u} C] [Preadditive C] [Linear D5R C]
  {L X : C} (j : L ⟶ X) (p : X ⟶ L) (h : j ≫ p = 𝟙 L)
  {Γ E : Type u} [Ring Γ] [Algebra D5R Γ] [Ring E] [Algebra D5R E]
  (q : Γ ≃ₐ[D5R] End X) (i : Γ →ₐ[D5R] E) (inj : Function.Injective i)
  (a : Γ) (mark : q a = p ≫ j)

include h mark in
theorem scalar_off_original
    (framed : ∀ (P : Ideal D5R) [P.IsPrime], Zariski.smooth c P →
      ∃ (n : ℕ) (k : Fin n)
        (z : i.range →ₐ[D5R] Matrix (Fin n) (Fin n) (Localization P.primeCompl)),
        IsLocalizedModule P.primeCompl z.toLinearMap ∧
        z (i.rangeRestrict a) = Matrix.single k k 1) :
    Zariski.Off c (X:=D5R) (Y:=L ⟶ L)
      ((LinearMap.id : D5R →ₗ[D5R] D5R).smulRight (𝟙 L)) := by
  intro P hP hs
  letI : P.IsPrime := hP
  obtain ⟨n,k,z,hz,he⟩ := framed P hs
  let g := onImage q i inj
  have m : g (i.rangeRestrict a) = p ≫ j := onImage_unit q i inj a mark
  have hb := scalar_at_original j p h i g (i.rangeRestrict a) m P.primeCompl k z hz he
  have e : ((LinearMap.id : D5R →ₗ[D5R] D5R).smulRight (𝟙 L)) =
      (Algebra.linearMap D5R (End L)) := by
    apply LinearMap.ext
    intro r
    change r • 𝟙 L = algebraMap D5R (End L) r
    rw [Algebra.algebraMap_eq_smul_one,End.one_def]
  rw [e]
  exact hb

variable {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module D5R (N n)]
  [Module.Finite D5R i.range]
  {d₀ : E →ₗ[D5R] N 0} {d : ∀ n, N n →ₗ[D5R] N (n+1)}
  (ac : Augmented (M:=N) (i.toLinearMap : Γ →ₗ[D5R] E) d₀ d)
  {F : Trace.Frame D5R E} {H : ∀ n, Trace.Frame D5R (N n)} {Ext : ℕ → Type*}
  (du : Trace.ProperDuality F H i.range Ext d₀ d)

include ac du h mark in
theorem scalar_unit_original
    (framed : ∀ (P : Ideal D5R) [P.IsPrime], Zariski.smooth c P →
      ∃ (n : ℕ) (k : Fin n)
        (z : i.range →ₐ[D5R] Matrix (Fin n) (Fin n) (Localization P.primeCompl)),
        IsLocalizedModule P.primeCompl z.toLinearMap ∧
        z (i.rangeRestrict a) = Matrix.single k k 1) :
    Function.Bijective (fun r : D5R => r • 𝟙 L) := by
  have off := scalar_off_original c j p h q i ac.inject a mark framed
  have e : ((LinearMap.id : D5R →ₗ[D5R] D5R).smulRight (𝟙 L)) =
      (Algebra.linearMap D5R (End L)) := by
    apply LinearMap.ext
    intro r
    change r • 𝟙 L = algebraMap D5R (End L) r
    rw [Algebra.algebraMap_eq_smul_one,End.one_def]
  rw [e] at off
  have result := scalar_extend_original j p h i ac du (onImage q i ac.inject) (Local.pair c)
    (Zariski.on_principal off _ (Local.read_y c))
    (Zariski.on_principal off _ (Local.read_z c)).2
  have he : (fun r : D5R => r • 𝟙 L) = algebraMap D5R (End L) := by
    funext r
    exact DFunLike.congr_fun e r
  rw [he]
  exact result
end D5

#print axioms scalar_off_original
#print axioms scalar_unit_original
end HigherReconstruction.D5Contact.Formal.Geometry.UnitLine

