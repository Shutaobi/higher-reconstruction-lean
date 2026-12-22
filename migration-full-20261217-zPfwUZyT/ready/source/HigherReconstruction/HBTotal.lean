import HigherReconstruction.HBColumns

/-!
# Every tuple of central McKay columns lifts to one element of M
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R Γ P Q M : Type u} [CommRing R] [Ring Γ] [Algebra R Γ]
  [Ring P] [Algebra R P] [AddCommGroup Q] [Module R Q] [AddCommGroup M] [Module R M]
set_option maxHeartbeats 1300000

open FiniteQuotient FiniteQuotient.Standard
namespace Atlas
variable (D : Atlas R Γ M)



def bundle (x : Tag → Γ) : Γ := ∑ j, D.vertex j * x j * D.e

theorem single (x : Tag → Γ) (j : Tag) :
    D.vertex j * D.place (D.read (D.bundle x)) = D.vertex j * x j * D.e := by
  have h : D.vertex j * D.bundle x = D.vertex j * x j * D.e := by
    rw [bundle,Finset.mul_sum,Finset.sum_eq_single j]
    · rw [←mul_assoc,←mul_assoc,D.orthogonal,if_pos rfl]
    · intro k _ hk
      rw [←mul_assoc,←mul_assoc,D.orthogonal,if_neg (Ne.symm hk),zero_mul,zero_mul]
    · simp
  have q : D.vertex j * (1-D.e) = D.vertex j := by
    rw [mul_sub,mul_one,D.right_orthogonal,sub_zero]
  rw [D.place_read,←mul_assoc,←mul_assoc,q,h,mul_assoc,D.e_self]

variable {t : R} {i : Γ →ₐ[R] P} {N : ℕ → Type u}
    [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
    {d₀ : P →ₗ[R] N 0} {d : ∀ n, N n →ₗ[R] N (n+1)}
    (s : Central t i.toLinearMap d₀ d)

theorem restrict_onto : Function.Surjective (D.restrict t s.original.zero) := by
  intro y
  have lift (j : Tag) : ∃ a : Γ, reduce t P (i a) = (y j).val := by
    obtain ⟨a,ha⟩ := s.onto ⟨(y j).val,(y j).property.1⟩
    exact ⟨a,congrArg Subtype.val ha⟩
  choose x hx using lift
  refine ⟨D.read (D.bundle x),funext fun j => Subtype.ext ?_⟩
  rw [D.restrict_at,D.single,map_mul i,map_mul i,←sand_apply (R:=R),←cut_apply,hx]
  exact ((column_mem _).mp (y j).property).2

def splitColumns : Mod t M ≃ₗ[R] D.Family t i d₀ := by
  have eq : multiples t M = LinearMap.ker (D.restrict t s.original.zero) :=
    Submodule.ext fun x => (D.restrict_zero s.original.zero (s.regular 0) s.original.inject x).symm
  exact (Submodule.quotEquivOfEq _ _ eq).trans
    ((D.restrict t s.original.zero).quotKerEquivOfSurjective (D.restrict_onto s))

theorem column_at (x : M) (j : Tag) :
    (D.splitColumns s (reduce t M x) j).val =
      reduce t P (i (D.vertex j * D.place x)) := D.restrict_at t s.original.zero x j

#print axioms splitColumns
#print axioms column_at

end Atlas
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

