import HigherReconstruction.DiagonalBRTVFramedTaylorChain31
import HigherReconstruction.DiagonalYonedaInterface
import HigherReconstruction.DiagonalHolimInvariance

/-! The external inverse is tied to the very same strict dg arrow:
one unary right-inverse homotopy forces the decoded non-strict
inverse to be a quasi-isomorphism on the original complexes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Presented
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.DiagonalTower
universe u v w w'
variable {k : Type u} [Field k]
  {D E : DiagonalDGA.Algebra.{u,v} k}
  {A : Type w} {B : Type w'} {g : A → ℤ} {h : B → ℤ}
  {r : List A → Letters k A} {s : List B → Letters k B}
  (U : Presented D g r) (V : Presented E h s)
  (f : DiagonalDGA.Morphism (RingHom.id k) D E)
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 135000

def actualIdentityScalarChain31 : Chain D.c E.c where
  app n :=
    { toFun := f.f.app n
      map_add' x y := (f.f.app n).map_add x y
      map_smul' a x := by
        have e := (f.f.app n).map_smul a x
        exact e }
  comm n x := f.f.comm n x

theorem actualIdentityScalarChain_quasi31 (hf : Quasi f.f) :
    Quasi (actualIdentityScalarChain31 f) :=
  ⟨hf.lift,hf.detect⟩

private theorem actualChain_id_quasi31 (E : DiagonalDGA.Algebra.{u,v} k) :
    Quasi (Chain.id E.c) := by
  constructor
  · intro n y hy
    exact ⟨y,hy,0,by simp [Chain.id]⟩
  · intro n x _ hx
    exact hx

structure OriginalSingleInverse31 where
  terms : List B → Letters k A
  empty : terms [] = 0
  grade : Graded h g terms
  chain : (expand terms).comp (insertionBar h s) = (insertionBar g r).comp (expand terms)
  inverseAtUnary : Homotopy (Chain.id E.c)
    ((actualIdentityScalarChain31 f).comp (V.framedTaylorChain31 U grade chain))

theorem originalSingleInverse_quasi31 (hf : Quasi f.f)
    (p : OriginalSingleInverse31 U V f) : Quasi (V.framedTaylorChain31 U p.grade p.chain) := by
  exact Quasi.cancel (actualIdentityScalarChain_quasi31 f hf)
    (Quasi.of_homotopy (actualChain_id_quasi31 E) p.inverseAtUnary)

#print axioms actualIdentityScalarChain31
#print axioms actualIdentityScalarChain_quasi31
#print axioms originalSingleInverse_quasi31
end HigherReconstruction.Characteristic.Unfold.Presented
