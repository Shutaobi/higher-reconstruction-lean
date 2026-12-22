import HigherReconstruction.HHRebaseSimple

/-!
# The same independent resolutions compute the transported matrix

Changing the degree-zero quotient changes no underlying dg target
over Q. We check K-projectivity by returning an arbitrary acyclic
test object to the original coordinates. The Hom complexes in both
Ext conventions then have identical terms and differentials.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


variable {P : DGSide U Q}
variable {X : Type u} [AddCommGroup X] [Module k X]

def target (D : Target P X) : Target (dg φ P) X where
  action := D.action
  δ := D.δ
  weight := D.weight
  square := D.square
  δ_grade := D.δ_grade
  act_grade := D.act_grade
  leibniz := D.leibniz

def back (D : Target (dg φ P) X) : Target P X where
  action := D.action
  δ := D.δ
  weight := D.weight
  square := D.square
  δ_grade := D.δ_grade
  act_grade := D.act_grade
  leibniz := D.leibniz

theorem projective (D : Target P X) (h : D.KProjective) : (target φ D).KProjective := by
  intro Y _ _ W acyclic p f hf closed
  exact h Y (back φ W) acyclic p f hf closed

def resolutions (L : Resolutions P) : Resolutions (dg φ P) := fun i =>
  let D := L (simple φ i)
  { X := D.X
    dg := target φ D.dg
    spans := D.spans
    projective := projective φ D.dg D.projective
    ε := D.ε
    homogeneous := D.homogeneous
    chain := D.chain
    lift := D.lift
    reflect := D.reflect }

variable (L : Resolutions P)

theorem linearSystem_eq (i : Pair k R) :
    linearResolved (resolutions φ L i.1) (rightAct k R i.2.carrier) =
      linearResolved (L (pair φ i).1) (rightAct k S (pair φ i).2.carrier) := rfl

theorem system_eq (i : Pair k R) :
    resolvedSystem (resolutions φ L i.1) (rightAct k R i.2.carrier) =
      resolvedSystem (L (pair φ i).1) (rightAct k S (pair φ i).2.carrier) := rfl

def cohomCongr {D E : LinearSystem k} (e : D = E) (j : ℤ) :
    D.H j ≃ₗ[k] E.H j := by
  subst E
  exact LinearEquiv.refl k _

def extEquiv (i : Pair k R) (j : ℤ) :
    pairLinear (resolutions φ L) i j ≃ₗ[k] pairLinear L (pair φ i) j :=
  cohomCongr (linearSystem_eq φ L i) (j-1)

theorem extRank (i : Pair k R) (j : ℤ) :
    Module.finrank k (pairLinear (resolutions φ L) i j) =
      Module.finrank k (pairLinear L (pair φ i) j) :=
  (extEquiv φ L i j).finrank_eq

theorem extBound (d : ℤ) (h : ∀ i j, d < j → Subsingleton (pairExt L i j)) :
    ∀ i j, d < j → Subsingleton (pairExt (resolutions φ L) i j) :=
  fun i j hj => (congrArg (fun D : HHArityCone.System => Subsingleton (D.H (j-1)))
    (system_eq φ L i)).mpr (h (pair φ i) j hj)

end HigherReconstruction.HHPrimitive.Rebase
