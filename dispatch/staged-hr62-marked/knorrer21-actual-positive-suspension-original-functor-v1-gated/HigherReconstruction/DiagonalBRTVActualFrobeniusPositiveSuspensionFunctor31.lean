import HigherReconstruction.DiagonalBRTVActualFrobeniusChosenSuspensionClassMap31

/-! The actual positive suspension endofunctor of the existing ordinary
stable-CM category. Its object is the quotient of a chosen original
finite-free row; its arrow is the actual suspended quotient class.
No inverse shift, integer coherence or triangle is asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

variable {k I R : Type} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
    {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def actualOrdinaryStableCMPositiveSuspensionRow31 (aAff : Affine F) {d : ℕ}
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) (A : CMObj R d) :
    ActualFrobeniusProjectiveRow31 A :=
  Classical.choice (actualFrobeniusProjectiveRow_nonempty31 s aAff d hcard hBase A)

def actualOrdinaryStableCMPositiveSuspensionFunctor31 (aAff : Affine F) {d : ℕ}
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) :
    letI := actualOrdinaryStableCMCategory31 R d
    CMObj R d ⥤ CMObj R d := by
  letI := actualOrdinaryStableCMCategory31 R d
  let E := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase
  refine {
    obj := fun A => (E A).S
    map := fun {A B} f => actualFrobeniusChosenSuspensionMap31 (E A) (E B) f
    map_id := ?_
    map_comp := ?_ }
  · intro A
    exact actualFrobeniusChosenSuspensionMap_id31 (E A)
  · intro A B C f g
    exact actualFrobeniusChosenSuspensionMap_comp31 (E A) (E B) (E C) f g

theorem actualOrdinaryStableCMPositiveSuspension_obj31 (aAff : Affine F) {d : ℕ}
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) (A : CMObj R d) :
    letI := actualOrdinaryStableCMCategory31 R d
    (actualOrdinaryStableCMPositiveSuspensionFunctor31 s aAff hcard hBase).obj A =
      (actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase A).S := rfl

theorem actualOrdinaryStableCMPositiveSuspension_map_of_lift31 (aAff : Affine F) {d : ℕ}
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) {A B : CMObj R d}
    (f : A.val.M →ₗ[R] B.val.M) :
    let E := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase A
    let H := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase B
    letI := actualOrdinaryStableCMCategory31 R d
    ∀ (u : E.J.val.M →ₗ[R] H.J.val.M) (v : E.S.val.M →ₗ[R] H.S.val.M),
      (∀ x, u (E.row.i x) = H.row.i (f x)) →
      (∀ y, v (E.row.p y) = H.row.p (u y)) →
      (actualOrdinaryStableCMPositiveSuspensionFunctor31 s aAff hcard hBase).map
        (actualOrdinaryStableCMClass31 R d (U:=A) (V:=B) f) =
      actualOrdinaryStableCMClass31 R d (U:=E.S) (V:=H.S) v :=
  fun u v hu hv =>
    actualFrobeniusChosenSuspensionMap_mkQ31
      (actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase A)
      (actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase B) f u v hu hv

#print axioms actualOrdinaryStableCMPositiveSuspensionRow31
#print axioms actualOrdinaryStableCMPositiveSuspensionFunctor31
#print axioms actualOrdinaryStableCMPositiveSuspension_obj31
#print axioms actualOrdinaryStableCMPositiveSuspension_map_of_lift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
