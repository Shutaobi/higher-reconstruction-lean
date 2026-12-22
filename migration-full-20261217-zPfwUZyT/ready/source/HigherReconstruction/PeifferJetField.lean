import HigherReconstruction.PeifferJetBasis

/-! # Actual base-change morphism of finite disk quotients
No claim of an ordinary tensor identity for the full power-series rings. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w
open ContactFormal ContactFormal.Adic ContactFormal.Series MvPowerSeries
namespace Disk
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J]
  {n : ℕ}
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

variable {K : Type w} [Field K] (φ : k →+* K)

def extend (J : Type v) [Fintype J] [DecidableEq J] (n : ℕ) : Layer k J n →+* Layer K J n :=
  Ideal.Quotient.lift _ ((cut (k:=K) (coordIdeal K J) n).toRingHom.comp
    (MvPowerSeries.map φ)) (by
    intro f hf
    have h := (entries_zero f).mp ((cut_zero (k:=k) (coordIdeal k J)).mpr hf)
    apply (entries_zero (MvPowerSeries.map φ f)).mpr
    intro i
    unfold entry at *
    rw [coeff_map,h,map_zero])

theorem extend_cut (f : MvPowerSeries J k) :
    extend φ J n (cut (k:=k) (coordIdeal k J) n f) =
      cut (k:=K) (coordIdeal K J) n (MvPowerSeries.map φ f) := rfl

theorem extend_repr (x : Layer k J n) (i : Axis J n) :
    (basis K J n).repr (extend φ J n x) i = φ ((basis k J n).repr x i) := by
  obtain ⟨f,rfl⟩ := cut_surjective (k:=k) (coordIdeal k J) x
  rw [extend_cut,basis_rep,basis_rep]
  exact MvPowerSeries.coeff_map _ _ _

theorem extend_basis (i : Axis J n) : extend φ J n (basis k J n i) = basis K J n i := by
  apply (basis K J n).repr.injective
  ext j
  rw [extend_repr,Module.Basis.repr_self,Module.Basis.repr_self]
  simp only [Finsupp.single_apply]
  split <;> simp

#print axioms extend_repr
#print axioms extend_basis
end Disk
end HigherReconstruction.ContactDescent

