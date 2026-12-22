import HigherReconstruction.D5GeoCompletedChartUnitMatrix
import HigherReconstruction.D5GeoCompletedChartSectionRange
import HigherReconstruction.GGZariski
import HigherReconstruction.D5GeoDuality

/-! Extend the **actual scalar map** along the dy,dz opens of the D₅
germ. Its scalar source is reflexive. Cancellation in its target
comes from the same crepant Čech range as the bundle, not from a
second realization of the unit. The local input is the geometric
framed restriction of that range at the marked extending vertex. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.UnitLine
open CategoryTheory Cech GenericDoubleRoot Singular Moment.Transfer
universe u v
set_option maxHeartbeats 2600000
set_option maxRecDepth 8400
set_option synthInstance.maxHeartbeats 220000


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

variable {K : Type u} [Field K] [CharZero K] {c : K}
local notation "R" => Local.BaseRing c
variable {C : Type v} [Category.{u} C] [Preadditive C] [Linear R C]
  {L X : C} (j : L ⟶ X) (p : X ⟶ L) (h : j ≫ p = 𝟙 L)
  {Γ E : Type u} [Ring Γ] [Algebra R Γ] [Ring E] [Algebra R E]
  (q : Γ ≃ₐ[R] End X) (i : Γ →ₐ[R] E) (inj : Function.Injective i)
  (a : Γ) (mark : q a = p ≫ j)

local notation "ι" => (lineIn R j p)
local notation "ε" => (lineMark j p)
local notation "f" => (Algebra.linearMap R (End L))
local notation "w" => (onImage q i inj)

include h mark in
theorem scalar_off_original
    (framed : ∀ (P : Ideal R) [P.IsPrime], Zariski.smooth c P →
      ∃ (n : ℕ) (k : Fin n)
        (z : i.range →ₐ[R] Matrix (Fin n) (Fin n) (Localization P.primeCompl)),
        IsLocalizedModule P.primeCompl z.toLinearMap ∧
        z (i.rangeRestrict a) = Matrix.single k k 1) :
    Zariski.Off c f := by
  intro P hP hs
  letI : P.IsPrime := hP
  obtain ⟨n,k,z,hz,he⟩ := framed P hs
  let z' := z.comp (w).symm.toAlgHom
  letI : IsLocalizedModule P.primeCompl z.toLinearMap := hz
  letI : IsLocalizedModule P.primeCompl z'.toLinearMap := by
    change IsLocalizedModule P.primeCompl (z.toLinearMap.comp (w).symm.toLinearEquiv.toLinearMap)
    infer_instance
  have hm : w (i.rangeRestrict a) = p ≫ j := onImage_unit q i inj a mark
  have he' : z' ε = Matrix.single k k 1 := by
    change z ((w).symm (p ≫ j)) = _
    rw [←hm,AlgEquiv.symm_apply_apply,he]
  exact ⟨(Zariski.test_inj P.primeCompl f).mpr
      (unit_zero_clear j p P.primeCompl k z' he'),
    (Zariski.test_surj P.primeCompl f).mpr
      (unit_fraction_clear j p h P.primeCompl k z' he')⟩

variable {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
  [Module.Finite R i.range]
  {d₀ : E →ₗ[R] N 0} {d : ∀ n, N n →ₗ[R] N (n+1)}
  (ac : Augmented (M:=N) i.toLinearMap d₀ d)
  {F : Trace.Frame R E} {H : ∀ n, Trace.Frame R (N n)} {Ext : ℕ → Type*}
  (du : Trace.ProperDuality F H i.range Ext d₀ d)

include ac du h mark in
theorem scalar_unit_original
    (framed : ∀ (P : Ideal R) [P.IsPrime], Zariski.smooth c P →
      ∃ (n : ℕ) (k : Fin n)
        (z : i.range →ₐ[R] Matrix (Fin n) (Fin n) (Localization P.primeCompl)),
        IsLocalizedModule P.primeCompl z.toLinearMap ∧
        z (i.rangeRestrict a) = Matrix.single k k 1) :
    Function.Bijective (algebraMap R (End L)) := by
  let α := onImage q i ac.inject
  have ac' : Augmented (M:=N) i.range.val.toLinearMap d₀ d := by
    refine ⟨fun x y eq => Subtype.ext eq,?_,ac.one,ac.higher⟩
    intro x
    rw [ac.zero]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨i.rangeRestrict u,rfl⟩
    · rintro ⟨u,rfl⟩
      exact u.property
  letI : Module.IsReflexive R i.range := Trace.global_reflexive du ac'
  let b : End L →ₗ[R] i.range := α.symm.toLinearEquiv.toLinearMap.comp ι
  have bi : Function.Injective b := α.symm.injective.comp (lineIn_injective R j p h)
  have nt (m : ℕ) : Function.Injective (fun x : End L => Local.dy c ^ m • x) := by
    intro x y eq
    apply bi
    apply (Local.pair c).smul_cancel m
    simpa only [map_smul] using congrArg b eq
  letI : Module.IsReflexive R R := scalar_reflexive R
  have off := scalar_off_original j p h q i ac.inject a mark framed
  exact (Local.pair c).extend (Zariski.on_principal off _ (Local.read_y c))
    (Zariski.on_principal off _ (Local.read_z c)).2 nt

#print axioms scalar_off_original
#print axioms scalar_unit_original
end HigherReconstruction.D5Contact.Formal.Geometry.UnitLine

