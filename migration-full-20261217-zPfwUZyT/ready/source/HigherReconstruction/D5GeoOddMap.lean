import HigherReconstruction.D5GeoStableHom

/-!
An odd cocycle gives a map from the given module to the opposite
cokernel. We use the first component; the second has the opposite
sign in the commuting square.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u

variable {K S R M N : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1100000

namespace Frame
variable (U : Frame F M) (V : Frame F.turn N) [Algebra K S]

theorem anticommute (z : F.ZU K) (w : Fin m → S) :
    F.d₀ (z.val.2 w) + z.val.1 (F.d₁ w)=0 :=
  LinearMap.congr_fun (congrArg Prod.snd (F.d_z z)) w

theorem odd_induce (z : F.ZU K) :
    ∃ a : M →ₗ[R] N, ∀ y, a (U.e.p y)=V.e.p (z.val.1 y) := by
  have v : F.d₀=V.e.i := V.first
  obtain ⟨b,hb⟩ := U.e.descend (V.e.p.comp z.val.1) (fun x => by
    have hz := eq_neg_of_add_eq_zero_left (anticommute z x)
    rw [LinearMap.comp_apply,← U.first,←neg_eq_iff_eq_neg.mpr hz,map_neg,v,V.e.zero,neg_zero])
  obtain ⟨a,ha⟩ := h.change b
  exact ⟨a,fun y => (ha _).trans (hb y)⟩

def oddAct (z : F.ZU K) : M →ₗ[R] N := (U.odd_induce V z).choose

theorem oddAct_on (z : F.ZU K) (w : Fin n → S) :
    U.oddAct V z (U.e.p w) = V.e.p (z.val.1 w) := (U.odd_induce V z).choose_spec w

theorem oddAct_onto (K : Type u) [Field K] [Algebra K S] :
    Function.Surjective (U.oddAct V (K:=K)) := by
  intro a
  obtain ⟨z,hz⟩ := U.liftOdd V K a
  refine ⟨z,LinearMap.ext fun v => ?_⟩
  obtain ⟨w,rfl⟩ := U.e.onto v
  rw [oddAct_on,hz]

theorem oddAct_right (x : F.ZU K) (a : F.ZE K) :
    U.oddAct V (F.zUE x a)=(U.oddAct V x).comp (U.act a) := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := U.e.onto v
  rw [LinearMap.comp_apply,oddAct_on,U.act_on,oddAct_on]
  rfl


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
