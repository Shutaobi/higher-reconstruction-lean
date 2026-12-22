import HigherReconstruction.GPReduce
import HigherReconstruction.FASequence

/-!
# Matrix factorization cokernels, regularity and effective specialization
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
    {m n p : ℕ} {f : S}
set_option maxHeartbeats 1000000



namespace MF
variable (F : MF S f m n)

abbrev Coker := (Fin n → S) ⧸ (LinearMap.range F.d₁)

def proj : (Fin n → S) →ₗ[S] F.Coker := (LinearMap.range F.d₁).mkQ

theorem proj_onto : Function.Surjective F.proj := Submodule.mkQ_surjective _

theorem proj_eq (v : Fin n → S) : F.proj v = 0 ↔ ∃ y, F.d₁ y = v := by
  change Submodule.Quotient.mk v = (0 : F.Coker) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  exact LinearMap.mem_range

theorem proj_zero (v : Fin m → S) : F.proj (F.d₁ v) = 0 :=
  (F.proj_eq _).mpr ⟨v,rfl⟩

theorem kill (a : F.Coker) : f • a = 0 := by
  obtain ⟨v,rfl⟩ := F.proj_onto a
  rw [←map_smul,←F.d₁₀,F.proj_zero]

theorem d₁_inj (regular : Function.Injective (f * ·)) : Function.Injective F.d₁ := by
  intro x y h
  have e := congrArg F.d₀ h
  rw [F.d₀₁,F.d₀₁] at e
  exact funext fun i => regular (congrFun e i)

theorem d₀_inj (regular : Function.Injective (f * ·)) : Function.Injective F.d₀ := by
  intro x y h
  have e := congrArg F.d₁ h
  rw [F.d₁₀,F.d₁₀] at e
  exact funext fun i => regular (congrFun e i)

open FiniteQuotient.Recognition.Periodic

def seq (regular : Function.Injective (f * ·)) :
    Slice S (Fin m → S) (Fin n → S) F.Coker where
  i := F.d₁
  p := F.proj
  inj := F.d₁_inj regular
  onto := F.proj_onto
  exactness := F.proj_eq

#print axioms seq
#print axioms kill

end MF

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

