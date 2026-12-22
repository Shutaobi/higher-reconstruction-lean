import HigherReconstruction.D5GeoCechRebase
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Quotient cochains for the exact central cut
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open scoped TensorProduct
universe u
variable {R A P Q L W : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q] [AddCommGroup L] [Module R L]
  [AddCommGroup W] [Module R W]
set_option maxHeartbeats 1200000



variable (t : R)

def multiples (P : Type u) [AddCommGroup P] [Module R P] : Submodule R P :=
  LinearMap.range (LinearMap.lsmul R P t)

abbrev Mod (P : Type u) [AddCommGroup P] [Module R P] := P ⧸ multiples t P

def reduce (P : Type u) [AddCommGroup P] [Module R P] : P →ₗ[R] Mod t P :=
  (multiples t P).mkQ

theorem onto (P : Type u) [AddCommGroup P] [Module R P] :
    Function.Surjective (reduce t P) := Submodule.mkQ_surjective _

theorem zero (x : P) : reduce t P x = 0 ↔ ∃ y, t • y = x := by
  change Submodule.Quotient.mk x = (0 : Mod t P) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

theorem kill (x : P) : reduce t P (t • x) = 0 := (zero t _).mpr ⟨x,rfl⟩

def cut (d : P →ₗ[R] Q) : Mod t P →ₗ[R] Mod t Q :=
  (multiples t P).liftQ ((reduce t Q).comp d) (by
    intro x hx
    obtain ⟨a,ha⟩ := hx
    change t • a = x at ha
    rw [LinearMap.mem_ker,LinearMap.comp_apply,←ha,map_smul,kill])

theorem cut_apply (d : P →ₗ[R] Q) (x : P) :
    cut t d (reduce t P x) = reduce t Q (d x) := rfl

theorem cut_comp (d : P →ₗ[R] Q) (g : Q →ₗ[R] L) :
    cut t (g.comp d) = (cut t g).comp (cut t d) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := onto t P x
  rfl

def Regular (P : Type u) [AddCommGroup P] [Module R P] : Prop :=
  Function.Injective (fun x : P => t • x)

theorem kills_zero (reg : Regular t P) (x : P) (h : t • x = 0) : x = 0 :=
  reg (h.trans (smul_zero _).symm)

#print axioms cut
#print axioms cut_comp

end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

