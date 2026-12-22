import HigherReconstruction.DiagonalBRTVFibreCoextendEvalOneNatural31
import HigherReconstruction.DiagonalTowerComplex

/-! Apply the literal quotient Hom(-,J) termwise to the supplied ambient
cochain, without imposing coherence on any injective term. The restricted
cochain has these same carriers, raw maps, and the original π action. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

abbrev actualAmbientModuleCatAt31 (J : Cochain.{u,u} S) (n : ℤ) : ModuleCat.{u} S :=
  ModuleCat.of S (J.X n)

def actualAmbientModuleCatD31 (J : Cochain.{u,u} S) (n : ℤ) :
    actualAmbientModuleCatAt31 J n ⟶ actualAmbientModuleCatAt31 J (n+1) :=
  ModuleCat.ofHom (J.d n)

def actualFibreQuotientHomRestrictedCochain31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    Cochain.{u,u} S where
  X n := actualFibreCoextendRestricted31 s (actualAmbientModuleCatAt31 J n)
  d n := actualFibreCoextendRestrictedMap31 s (actualAmbientModuleCatD31 J n)
  dd n x := actualFibreCoextendRestrictedMap_sq_zero31 s
    (actualAmbientModuleCatD31 J n) (actualAmbientModuleCatD31 J (n+1)) (J.dd n) x

def actualFibreQuotientHomCochain31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    Cochain.{u,u} R where
  X n := actualFibreCoextendTerm31 s (actualAmbientModuleCatAt31 J n)
  d n := actualFibreCoextendTermMap31 s (actualAmbientModuleCatD31 J n)
  dd n x := (actualFibreQuotientHomRestrictedCochain31 s J).dd n x

def actualFibreQuotientHomEvalOneChain31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    Chain (actualFibreQuotientHomRestrictedCochain31 s J) J where
  app n := actualFibreCoextendEvalOne31 s (actualAmbientModuleCatAt31 J n)
  comm n x := (actualFibreCoextendEvalOne_naturality31 s (actualAmbientModuleCatD31 J n) x).symm

def actualAmbientEquationCochainMap31 (F : S) (J : Cochain.{u,u} S) : Chain J J where
  app n := LinearMap.lsmul S (J.X n) F
  comm n x := (J.d n).map_smul F x

#print axioms actualFibreQuotientHomRestrictedCochain31
#print axioms actualFibreQuotientHomCochain31
#print axioms actualFibreQuotientHomEvalOneChain31
#print axioms actualAmbientEquationCochainMap31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
