import HigherReconstruction.DiagonalFibreAdd
import HigherReconstruction.DiagonalMoritaRecognition
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial
namespace FirstJet
variable {m n : ℕ} {s : ℤ} {u v : End k I}
local notation "Ef" => Point.E (omitted0 k T)
local notation "em" => omitted0 k T
open DiagonalBar (Co symbol)
open DiagonalBar.Ordered (exacts insert_symbol homotopy_exact)
variable [CharZero k] {x y : L k T} {r t : ℤ} {f : Co k (Index k T)}
namespace Chart
variable (C : Chart T b)
variable {J₀ : Type v} [Fintype J₀] [DecidableEq J₀] {U : Finset J₀}
open GeneratorAction Keller
open Keller.Restriction
universe c d
variable {D₀ : Type c} [CategoryTheory.Category.{d} D₀] [CategoryTheory.Preadditive D₀]
  {D : Triangles D₀} {X Y : D₀} {A : Ambient k D}
  {b' : J₀ → P k J₀} (C' : Chart U b') (M : Restriction A b X) (N : Restriction A b' Y)
  (hM : Keller46 M) (hN : Keller46 N)
open DiagonalBar.Crossing.Two (Cocycle)
set_option maxRecDepth 4500


open PointRecovery PointRecovery.Morita DiagonalPowerBoxes Hyper
open Characteristic.Upper (Endk Retract)
universe w z
variable {J : Type w} {J' : Type z} [Fintype J] [Fintype J']
    {y w : J → I} {y' w' : J' → J₀} {a : Option I} {a' : Option J₀}
    (B : Blocks T b y w) (B' : Blocks U b' y' w')



variable (σ : Scalars N) (nF : PointRecovery.Corner.Normal a y w b)
    (nG : PointRecovery.Corner.Normal a' y' w' b')
set_option maxHeartbeats 1800000

/-- Ambient specialization, with no minimality or indecomposability
hypothesis on any representative. -/
structure FibreImage (C : Chart T b) (C' : Chart U b') (M : Restriction A b X)
    (N : Restriction A b' Y) (σ : Scalars N) (W : Potential k T) where
  obj : D₀
  pairAction : PairRestriction C M W obj
  target : TargetModel C' N σ obj
  enhancement : ∀ Z : Probe (R k I) (curvature C.F), Retract Z (C.twist W) →
    ∃ Z' : Probe (R k J₀) (curvature C'.F),
      Table.Path (Morita.pair (algebraMap k (R k I)) Z (C.twist W))
        (Morita.pair (algebraMap k (R k J₀)) Z' target.V)

include hM hN in
theorem arbitrary_add :
    ∃ W : Potential k T, ∀ (L₀ : D₀), PairRestriction C M W L₀ →
      ∀ P : TargetModel C' N σ L₀, Retracts P.V (PointRecovery.point C'.hb) := by
  obtain ⟨V,h⟩ := C.scalar_vanishing C' M N hM hN σ
  refine ⟨V,fun L₀ P₀ P => ?_⟩
  exact PointRecovery.Fibre.retract C'.hb P.V C'.clean.2 (TargetModel.nulls C' N P (h L₀ P₀))

include nF nG in
theorem from_fibre {W : Potential k T} (L : FibreImage C C' M N σ W)
    (splitL : Retracts L.target.V (PointRecovery.point C'.hb)) :
    Zigzag (primitiveEnd B C.hb) (primitiveEnd B' C'.hb) := by
  let O := C.change W
  let S := B.twistedSplit C.hb O (-1)
  obtain ⟨Z',F'⟩ := L.enhancement (B.primitiveTwist C.hb O (-1)) S
  have h := twist_link B C.hb O (-1)
  have hB := primitive_local B C.hb C.ad nF C.clean.2
  have hB' := primitive_local B' C'.hb C'.ad nG C'.clean.2
  exact compare_at_point (I:=J₀) (t:=curvature C'.F)
    (T:=Z') (L:=L.target.V) (K₀:=PointRecovery.point C'.hb) (P₀:=B'.primitive C'.hb)
    (U₀:=B.primitiveTwist C.hb O (-1)) (V₀:=C.twist W) (W₀:=B.primitive C.hb)
    (algebraMap k (R k I)) S h F' hB hB' splitL (B'.generated C'.hb)

include nF nG hM hN in
theorem proposition25_nonminimal (h : ∀ W : Potential k T,
    C.Generated W → Nonempty (FibreImage C C' M N σ W)) :
    Zigzag (B.ordinaryP C.ad (fun _ => false)).algebra
      (B'.ordinaryP C'.ad (fun _ => false)).algebra := by
  obtain ⟨W,e⟩ := C.arbitrary_add C' M N hM hN σ
  obtain ⟨L⟩ := h W (C.generated W)
  have z := C.from_fibre C' M N B B' σ nF nG L (e L.obj L.pairAction L.target)
  have l := B.paperIso C.hb C.ad
  have r := B'.paperIso C'.hb C'.ad
  exact (Zigzag.right l.arrow l.quasi).symm.trans (z.trans (Zigzag.right r.arrow r.quasi))

#print axioms arbitrary_add
#print axioms from_fibre
#print axioms proposition25_nonminimal
#check proposition25_nonminimal
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
