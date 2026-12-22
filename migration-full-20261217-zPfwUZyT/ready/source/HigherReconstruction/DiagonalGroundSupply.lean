import HigherReconstruction.DiagonalGroundContraction
import HigherReconstruction.DiagonalGroundMorphism
import HigherReconstruction.DiagonalInjectiveSupply
import HigherReconstruction.DiagonalCoinductionUnit

/-!
# A split embedding of every dg module into a coinduced K-injective

Over the ground field one can take the identity resolution. The
adjunction unit embeds M, and the counit retracts it over the field.
-/
namespace HigherReconstruction.DiagonalDGA.Ground
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
universe u v
variable {k : Type u} [Field k] {n q t : ℤ}
variable (A : Algebra.{u,max u v} k)

variable (M : ModuleR A.source)

def overField : Resolution ((structureMap A).res M) where
  J := (structureMap A).res M
  unit := Natural.id _
  iso := Natural.Iso.quasi (fun _ _ => Function.bijective_id)
  localizes := injective _

def read : Chain (((structureMap A).coind (overField A M).J).c ()) (M.c ()) where
  app n := {
    toFun := (((structureMap A).counit (overField A M).J).atObj ()).app n
    map_add' := map_add _
    map_smul' c z := map_smul
      ((((structureMap A).counit (overField A M).J).atObj ()).app n) c z }
  comm := (((structureMap A).counit (overField A M).J).atObj ()).comm

def supply : Supply A.source := fun N =>
  { J := (structureMap A).coind (overField A N).J
    good := ((structureMap A).coind_injective _ (overField A N).localizes).orthogonal
    i := (structureMap A).derivedUnit (overField A N)
    r := fun _ => read A N
    retract := fun _ n x => (structureMap A).triangle (overField A N) n x }

#print axioms overField
#print axioms supply
#check supply
end
end HigherReconstruction.DiagonalDGA.Ground
