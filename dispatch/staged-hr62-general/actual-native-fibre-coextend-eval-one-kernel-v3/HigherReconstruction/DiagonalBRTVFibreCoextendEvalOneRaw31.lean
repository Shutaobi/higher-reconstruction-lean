import HigherReconstruction.DiagonalBRTVQuotient
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.Isomorphisms

/-! Evaluation on 1 for the actual self-module R restricted along π.
Only the given surjectivity and kernel of π occur in the lift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

abbrev actualFibreRestrictedSelf31 (s : Fibre k R F) : ModuleCat.{u} S :=
  (ModuleCat.restrictScalars.{u,u,u} s.π.toRingHom).obj (ModuleCat.of R R)

def actualFibreQuotientLinear31 (s : Fibre k R F) : S →ₗ[S] actualFibreRestrictedSelf31 s where
  toFun a := s.π a
  map_add' a b := s.π.map_add a b
  map_smul' a b := by
    change s.π (a * b) = s.π a * s.π b
    exact s.π.map_mul a b

private theorem exists_factor_of_surjective_linear31 {A B M : Type u}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    [Module S A] [Module S B] [Module S M]
    (p : A →ₗ[S] B) (hp : Function.Surjective p) (q : A →ₗ[S] M)
    (hk : LinearMap.ker p ≤ LinearMap.ker q) :
    ∃ g : B →ₗ[S] M, ∀ a, g (p a) = q a := by
  let e := p.quotKerEquivOfSurjective hp
  let l := (LinearMap.ker p).liftQ q hk
  refine ⟨l.comp e.symm.toLinearMap, ?_⟩
  intro a
  have he : e (Submodule.Quotient.mk a) = p a :=
    LinearMap.quotKerEquivOfSurjective_apply_mk p hp a
  change l (e.symm (p a)) = q a
  have hm : e.symm (p a) = Submodule.Quotient.mk a :=
    (congrArg e.symm he.symm).trans (e.symm_apply_apply _)
  exact (congrArg l hm).trans (show l (Submodule.Quotient.mk a) = q a from rfl)

theorem actualFibreCoextendRaw_factor31 (s : Fibre k R F) (J : ModuleCat.{u} S)
    (x : J) (hx : F • x = 0) :
    ∃ g : actualFibreRestrictedSelf31 s →ₗ[S] J, ∀ a : S, g (s.π a) = a • x := by
  let p := actualFibreQuotientLinear31 s
  let q : S →ₗ[S] J :=
    { toFun := fun a => a • x
      map_add' := fun a b => add_smul a b x
      map_smul' := fun a b => by
        change (a * b) • x = a • b • x
        exact mul_smul a b x }
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨a, ha⟩ := s.onto (show R from y)
    exact ⟨a, ha⟩
  have hk : LinearMap.ker p ≤ LinearMap.ker q := by
    intro a ha
    have hpa : p a = (0 : actualFibreRestrictedSelf31 s) :=
      (show a ∈ LinearMap.ker p ↔ p a = 0 from LinearMap.mem_ker).mp ha
    have hz : s.π a = (0 : R) := hpa
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ((s.eq_zero a).mp hz)
    change a • x = 0
    rw [hb, mul_comm F b, mul_smul, hx, smul_zero]
  exact exists_factor_of_surjective_linear31 (k:=k) (I:=I) p hp q hk

theorem actualFibreCoextendRaw_on_pi31 (s : Fibre k R F) (J : ModuleCat.{u} S)
    (g : actualFibreRestrictedSelf31 s →ₗ[S] J) (a : S) :
    g (s.π a) = a • g (1 : R) := by
  have h : (a • (show actualFibreRestrictedSelf31 s from (1 : R))) = s.π a := by
    change s.π a * 1 = s.π a
    exact mul_one _
  rw [← h, LinearMap.map_smul]

theorem actualFibreCoextendRaw_evalOne_iff31 (s : Fibre k R F) (J : ModuleCat.{u} S)
    (x : J) :
    (∃ g : actualFibreRestrictedSelf31 s →ₗ[S] J, g (1 : R) = x) ↔ F • x = 0 := by
  constructor
  · rintro ⟨g, hg⟩
    have h := actualFibreCoextendRaw_on_pi31 s J g F
    rw [s.kill, map_zero, hg] at h
    exact h.symm
  · intro hx
    obtain ⟨g, hg⟩ := actualFibreCoextendRaw_factor31 s J x hx
    exact ⟨g, by simpa only [map_one, one_smul] using hg 1⟩

theorem actualFibreCoextendRaw_evalOne_injective31 (s : Fibre k R F) (J : ModuleCat.{u} S) :
    Function.Injective (fun g : actualFibreRestrictedSelf31 s →ₗ[S] J => g (1 : R)) := by
  intro g h e
  apply LinearMap.ext
  intro y
  obtain ⟨a, ha⟩ := s.onto (show R from y)
  have hy : (show actualFibreRestrictedSelf31 s from s.π a) = y := ha
  calc
    g y = g (s.π a) := congrArg g hy.symm
    _ = a • g (1 : R) := actualFibreCoextendRaw_on_pi31 s J g a
    _ = a • h (1 : R) := congrArg (fun x : J => a • x) e
    _ = h (s.π a) := (actualFibreCoextendRaw_on_pi31 s J h a).symm
    _ = h y := congrArg h hy

#print axioms actualFibreCoextendRaw_factor31
#print axioms actualFibreCoextendRaw_evalOne_iff31
#print axioms actualFibreCoextendRaw_evalOne_injective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
