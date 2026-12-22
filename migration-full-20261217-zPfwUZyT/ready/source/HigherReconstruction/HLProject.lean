import HigherReconstruction.GVPermute
import HigherReconstruction.HLLift

/-!
# Actual diagonal idempotents on the chosen sum of finite free covers
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.StablePair
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u
variable {R M N L P Q : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]
set_option maxHeartbeats 1400000


variable {ι : Type} [Finite ι] {A B C : ι → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]

variable [DecidableEq ι]

def pick (R : Type u) [CommRing R] (A : ι → Type u) [∀ i, AddCommGroup (A i)]
    [∀ i, Module R (A i)] (i : ι) : Module.End R (∀ j, A j) :=
  diagonal fun j => if j=i then LinearMap.id else 0

omit [Finite ι] in
theorem pick_at (i : ι) (v : ∀ j, A j) (j : ι) :
    pick R A i v j = if j=i then v j else 0 := by
  change (if j=i then (LinearMap.id : Module.End R (A j)) else 0) (v j) = _
  split <;> rfl

def Projection (e : M ≃ₗ[R] (∀ i, A i)) (f : Module.End R M) (i : ι) : Prop :=
  ∀ x j, e (f x) j = if j=i then e x j else 0

omit [Finite ι] in
theorem sum_induces (p : ∀ i, Slice R (B i) (C i) (A i))
    {e : M ≃ₗ[R] (∀ i, A i)} {i : ι} {f : Module.End R M} (z : Projection e f i) :
    Induces (sumCover e p) f (pick R B i) := by
  refine ⟨pick R C i,?_,?_⟩
  · intro v
    apply e.injective
    funext j
    rw [z]
    have r (w) : e ((sumCover e p).p w) j = (p j).p (w j) :=
      congrFun (e.apply_symm_apply _) j
    rw [r,r,pick_at]
    split
    · rfl
    · exact map_zero _
  · intro y
    funext j
    rw [pick_at]
    change (p j).i (pick R B i y j) = if j=i then (p j).i (y j) else 0
    rw [pick_at]
    split
    · rfl
    · exact map_zero _

#print axioms pick_at
#print axioms sum_induces

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.StablePair

