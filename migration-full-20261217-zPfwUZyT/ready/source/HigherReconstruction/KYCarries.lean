import HigherReconstruction.KYBasis
/-! Derive the two actual raw unit markings. This does not turn
mere unitality on cohomology into strict unitality of Taylor rows. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
open PointRecovery.Morita DiagonalEnriched DiagonalTower
open scoped Classical
universe u v w z a
variable {k : Type u} [Field k] {A : Type w} {O : Type z} {N : ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 5100
namespace ActiveRows

namespace MapRows
variable {M : Category.{u,u,v} k} {X : Fin 4 → M.Obj} {g : A → ℤ}
    {L : Layout O N} {H : Incidence A O}
    {m : Ops k A} {δ : Fin 4 → Mat k A N}
    (Z : MapRows (L:=L) (H:=H) m δ (FourBases.picked M X) g)
    {i : Fin 4} {o : O} {unit : O → A} {u : Mat k A N}
    (U : Mark L unit o i u) (tu : L.Typed H i i u)

def carried (live : M.dg.ident (X i) ≠ 0)
    (strict : Z.F [U.key tu] = (FourBases.picked M X).put i i 0 (M.dg.id (X i))) :
    Z.Carries U tu where
  idx := (FourBases.has_id live).choose
  basis := (FourBases.has_id live).choose_spec
  strict := strict.trans ((congrArg ((FourBases.picked M X).put i i 0)
    (FourBases.has_id live).choose_spec.symm).trans
      ((FourBases.picked M X).put_basis i i 0 (FourBases.has_id live).choose))

#print axioms carried
end MapRows
end ActiveRows
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
