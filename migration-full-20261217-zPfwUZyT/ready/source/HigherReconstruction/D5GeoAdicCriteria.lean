import HigherReconstruction.D5GeoJetStage
import HigherReconstruction.D5GeoJets

/-!
# Lifting compatible families to ambient Cauchy sequences

Precompleteness descends under any surjective ring homomorphism. In
four-variable power series the limit is given by a diagonal coefficient.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Jets
variable {A B : Type*} [CommRing A] [CommRing B]
  {I : Ideal A} {J : Ideal B} {q : A →+* B}

open AdicCompletion
theorem precomplete_quotient [IsPrecomplete I A] (p : A →+* B) (hp : Function.Surjective p) :
    IsPrecomplete (I.map p) B := by
  constructor
  intro f h
  have step (n : ℕ) : ∃ x : A, x ∈ I^n ∧ p x = f n - f (n+1) := by
    have he := smod.mp (h (Nat.le_succ n))
    rwa [← Ideal.map_pow,Ideal.mem_map_iff_of_surjective p hp] at he
  choose a ha ea using step
  obtain ⟨x,hx⟩ := hp (f 0)
  let g : ℕ → A := Nat.rec x fun n z => z - a n
  have hg (n : ℕ) : g (n+1) = g n - a n := rfl
  have eq (n : ℕ) : p (g n) = f n := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [hg,map_sub,ih,ea,sub_sub_cancel]
  have cg : IsAdicCauchy I A g := by
    rw [isAdicCauchy_iff]
    intro n
    rw [smod,hg,sub_sub_cancel]
    exact ha n
  obtain ⟨y,hy⟩ := IsPrecomplete.prec' (I:=I) g cg
  refine ⟨p y,fun n => ?_⟩
  rw [smod,← eq,← map_sub,← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (smod.mp (hy n))

end Jets

namespace Affine
open OrdinaryFamilyJet Singular
variable {K : Type*} [Field K]

theorem coeff_vanish {f : S K} {n : ℕ} (h : f ∈ ordinary K ^ n) (d : Exp)
    (hd : d.degree < n) : MvPowerSeries.coeff d f = 0 :=
  MvPowerSeries.coeff_of_lt_order ((ENat.coe_lt_coe.mpr hd).trans_le (order_ordinary h))

theorem separated {f : S K} (h : ∀ n : ℕ, f ∈ ordinary K ^ n) : f = 0 := by
  ext d
  rw [map_zero]
  exact coeff_vanish (h (d.degree+1)) d (Nat.lt_succ_self _)

theorem complete : IsAdicComplete (ordinary K) (S K) where
  haus' f hf := separated fun n => by simpa using Jets.smod.mp (hf n)
  prec' g hg := by
    let f : S K := fun d => MvPowerSeries.coeff d (g (d.degree+1))
    refine ⟨f,fun n => Jets.smod.mpr (ordinary_order (MvPowerSeries.nat_le_order ?_))⟩
    intro d hd
    have he := coeff_vanish (Jets.smod.mp (hg (show d.degree+1 ≤ n from hd))) d
      (Nat.lt_succ_self _)
    rw [map_sub,sub_eq_zero] at he
    rw [map_sub,sub_eq_zero]
    exact he.symm

end Affine

end HigherReconstruction.D5Contact.Formal.Geometry
