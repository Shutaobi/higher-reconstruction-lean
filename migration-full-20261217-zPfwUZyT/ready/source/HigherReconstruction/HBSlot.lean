import HigherReconstruction.HACentral

/-!
# The labelled vertex columns as literal subspaces of reduced Čech cochains
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R Γ P Q M : Type u} [CommRing R] [Ring Γ] [Algebra R Γ]
  [Ring P] [Algebra R P] [AddCommGroup Q] [Module R Q] [AddCommGroup M] [Module R M]
set_option maxHeartbeats 1300000



variable (R) in
def sandwich (a b : P) : P →ₗ[R] P :=
  (LinearMap.mulLeft R a).comp (LinearMap.mulRight R b)

theorem sand_apply (a b x : P) : sandwich R a b x = a*x*b := (mul_assoc a x b).symm

/-- The fixed submodule of the two vertex actions within the kernel of
the reduced degree-zero Čech differential. -/
def column (t : R) (d : P →ₗ[R] Q) (a b : P) : Submodule R (Mod t P) :=
  LinearMap.ker (cut t d) ⊓ LinearMap.ker (cut t (sandwich R a b) - LinearMap.id)

theorem column_mem {a b : P} {d : P →ₗ[R] Q} {t : R} (x : Mod t P) :
    x ∈ column t d a b ↔
      cut t d x = 0 ∧ cut t (sandwich R a b) x = x := by
  rw [column,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,
    LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]

theorem column_time {t : R} {a b : P} {d : P →ₗ[R] Q}
    (x : column t d a b) : t • x = 0 := by
  apply Subtype.ext
  change t • (x.val : Mod t P) = 0
  obtain ⟨y,hy⟩ := onto t P x.val
  rw [←hy,←map_smul,kill]

theorem slot {t : R} {i : Γ →ₐ[R] P} {d : P →ₗ[R] Q} {a b x : Γ}
    (z : Function.Exact i.toLinearMap d) (h : a*x*b=x) :
    reduce t P (i x) ∈ column t d (i a) (i b) := by
  rw [column_mem,cut_apply,cut_apply,sand_apply,←map_mul,←map_mul,h]
  exact ⟨by rw [show d (i x) = 0 from z.apply_apply_eq_zero x,map_zero],rfl⟩

#print axioms slot
#print axioms column_time

end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

