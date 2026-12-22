import HigherReconstruction.HBVertex

/-!
# Actual cochain-level vertex maps and their common kernel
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



abbrev Piece (t : R) (i : Γ →ₐ[R] P) (d : P →ₗ[R] Q) (j : Tag) :=
  column t d (i (D.vertex j)) (i D.e)

abbrev Family (t : R) (i : Γ →ₐ[R] P) (d : P →ₗ[R] Q) :=
  ∀ j : Tag, D.Piece t i d j

variable (t : R) {i : Γ →ₐ[R] P} {d : P →ₗ[R] Q} (z : Function.Exact i.toLinearMap d)

def restrict : M →ₗ[R] D.Family t i d :=
  LinearMap.pi fun j =>
    ((reduce t P).comp (i.toLinearMap.comp (D.place.comp (D.mark j)))).codRestrict _
      (fun x => slot z (D.projected j x))

theorem restrict_at (x : M) (j : Tag) :
    (D.restrict t z x j).val = reduce t P (i (D.vertex j * D.place x)) := by
  rw [←D.on_mark];rfl

theorem recover (x : M) :
    ∑ j : Tag, (D.restrict t z x j).val = reduce t P (i (D.place x)) := by
  simp_rw [D.restrict_at]
  rw [←map_sum,←map_sum,←Finset.sum_mul,D.vertex_sum,D.on_left]

variable {t}
theorem restrict_zero (reg : Regular t Q) (inj : Function.Injective i) (x : M) :
    D.restrict t z x = 0 ↔ ∃ y, t • y=x := by
  constructor
  · intro hx
    have r : reduce t P (i (D.place x)) = 0 := by
      rw [←D.recover t z,hx]
      simp
    have s : reduce t Γ (D.place x) = 0 := by
      apply inject_cut (i:=i.toLinearMap) inj z reg
      rw [map_zero]
      exact r
    obtain ⟨a,ha⟩ := (zero t _).mp s
    exact ⟨D.read a,by rw [←map_smul,ha,D.read_place]⟩
  · rintro ⟨y,rfl⟩
    rw [map_smul]
    exact funext fun j => column_time (D.restrict t z y j)

#print axioms restrict
#print axioms restrict_zero

end Atlas
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

