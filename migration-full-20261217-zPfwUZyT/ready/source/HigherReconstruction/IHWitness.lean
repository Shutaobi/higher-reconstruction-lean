import HigherReconstruction.IHLine
import HigherReconstruction.IHInjective

/-!
# A chosen Matlis hull, constructed from the given coefficient field only
-/
noncomputable section
namespace HigherReconstruction.Matlis.Hull
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 35000
variable {k R D : Type u} [Field k] [CommRing R] [Algebra k R] [AddCommGroup D] [Module R D]


/-- An actual injective module with its own essential marked residue line. -/
structure Witness (k R : Type u) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] where
  E : Type u
  [add : AddCommGroup E]
  [field : Module k E]
  [base : Module R E]
  [scalar : IsScalarTower k R E]
  [inj : Module.Injective R E]
  seed : Seed k (maximalIdeal R) E

attribute [instance] Witness.add Witness.field Witness.base Witness.scalar Witness.inj
attribute [local instance] action tower coinduced

variable [IsLocalRing R] (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

def inside (P : Submodule R (R →ₗ[k] k)) (core : Core (line res) P) :
    Seed k (maximalIdeal R) P where
  z := ⟨line res,core.1⟩
  nz := fun e => nonzero res (congrArg Subtype.val e)
  ann := fun r hr => Subtype.ext (annihilated res r hr)
  essential := by
    intro V nv
    obtain ⟨x,hx,nz⟩ := (Submodule.ne_bot_iff _).mp nv
    obtain ⟨a,ha⟩ := core.2 x.val x.property (fun h => nz (Subtype.ext h))
    refine ⟨1,one_ne_zero,?_⟩
    rw [one_smul,←(show a • x = (⟨line res,core.1⟩ : P) from Subtype.ext ha)]
    exact V.smul_mem a hx

/-- The underlying submodule of Homₖ(R,k), chosen once. -/
def space : Submodule R (R →ₗ[k] k) := Classical.choose (envelope (annihilated res))

theorem space_spec : Core (line res) (space res) ∧ Module.Injective R (space res) :=
  Classical.choose_spec (envelope (annihilated res))

def build : Witness k R where
  E := space res
  inj := (space_spec res).2
  seed := inside res _ (space_spec res).1

theorem distinguished : ((build res).seed.z : space res).val = line res := rfl

#print axioms inside
#print axioms space_spec
#print axioms build
#print axioms distinguished

end HigherReconstruction.Matlis.Hull

