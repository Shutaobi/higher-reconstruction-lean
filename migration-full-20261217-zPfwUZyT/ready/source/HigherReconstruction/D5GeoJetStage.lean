import HigherReconstruction.D5GeoJetDescent
import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
# Recognition by finite jets: stages, existence and uniqueness

This works for different ideals on different rings. No comparison map
between *completed* rings is postulated.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Jets
variable {A B : Type*} [CommRing A] [CommRing B]
  {I : Ideal A} {J : Ideal B} {q : A →+* B}

open AdicCompletion

theorem smod {x y : A} :
    x ≡ y [SMOD (I • ⊤ : Ideal A)] ↔ x - y ∈ I := by simp [SModEq.sub_mem]

theorem separate [IsHausdorff J B] {x y : B}
    (h : ∀ n : ℕ, Ideal.Quotient.mk (J^n) x = Ideal.Quotient.mk (J^n) y) : x = y :=
  (IsHausdorff.eq_iff_smodEq (I:=J)).mpr fun n => smod.mpr (Ideal.Quotient.eq.mp (h n))

namespace Recognizes
variable (h : Recognizes I J q)

def stageMap (n : ℕ) : A ⧸ I^n →+* B ⧸ J^n :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp q) (by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h.strict n _).mpr hx))

theorem stage_apply (n : ℕ) (x : A) :
    h.stageMap n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (q x) := rfl

theorem stage_bijective (n : ℕ) : Function.Bijective (h.stageMap n) := by
  constructor
  · intro x y e
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    rwa [stage_apply,stage_apply,Ideal.Quotient.eq,← map_sub,h.strict,← Ideal.Quotient.eq] at e
  · intro x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a,ha⟩ := h.dense n b
    exact ⟨Ideal.Quotient.mk _ a,(Ideal.Quotient.eq.mpr ha).symm⟩

def stage (n : ℕ) : A ⧸ I^n ≃+* B ⧸ J^n := RingEquiv.ofBijective _ (h.stage_bijective n)

def view (n : ℕ) : AdicCompletion I A →+* B ⧸ J^n :=
  (h.stageMap n).comp (evalₐ I n).toRingHom

theorem view_mk (n : ℕ) (u : AdicCauchySequence I A) :
    h.view n (AdicCompletion.mk I A u) = Ideal.Quotient.mk _ (q (u.val n)) := by
  change h.stageMap n (evalₐ I n (AdicCompletion.mk I A u)) = _
  rw [evalₐ_mk,stage_apply]

theorem view_ext {x y : AdicCompletion I A}
    (e : ∀ n, h.view n x = h.view n y) : x = y := by
  obtain ⟨u,rfl⟩ := mk_surjective I A x
  obtain ⟨v,rfl⟩ := mk_surjective I A y
  apply Subtype.ext
  funext n
  have he := e n
  rw [view_mk,view_mk,Ideal.Quotient.eq,← map_sub,h.strict] at he
  exact smod.mpr he

theorem limit [IsPrecomplete J B] (x : AdicCompletion I A) :
    ∃ b : B, ∀ n, Ideal.Quotient.mk (J^n) b = h.view n x := by
  obtain ⟨u,rfl⟩ := mk_surjective I A x
  obtain ⟨b,hb⟩ := IsPrecomplete.prec' (I:=J) (fun n => q (u.val n)) (by
    intro m n hmn
    rw [smod,← map_sub,h.strict]
    exact smod.mp (u.property hmn))
  exact ⟨b,fun n => by rw [view_mk];exact (Ideal.Quotient.eq.mpr (smod.mp (hb n))).symm⟩

theorem approximants (b : B) :
    ∃ x : AdicCompletion I A, ∀ n, h.view n x = Ideal.Quotient.mk (J^n) b := by
  choose a ha using fun n => h.dense n b
  have ca : IsAdicCauchy I A a := by
    intro m n hmn
    rw [smod,← h.strict,map_sub]
    simpa using Ideal.sub_mem _ (Ideal.pow_le_pow_right hmn (ha n)) (ha m)
  refine ⟨AdicCompletion.mk I A ⟨a,ca⟩,fun n => ?_⟩
  rw [view_mk]
  exact (Ideal.Quotient.eq.mpr (ha n)).symm

end Recognizes

end Jets

end HigherReconstruction.D5Contact.Formal.Geometry
