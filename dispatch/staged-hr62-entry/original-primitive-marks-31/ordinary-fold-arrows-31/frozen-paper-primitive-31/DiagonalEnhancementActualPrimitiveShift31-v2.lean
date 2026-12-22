import HigherReconstruction.DiagonalEnhancementPrimitive
import HigherReconstruction.DiagonalMoritaActualPrimitiveShift31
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




variable {P₀ : C.SpaceOf → Prop} {Q₀ : C'.SpaceOf → Prop}
    (S₀ : C.Support P₀) (r₀ : Route (C.context P₀) (C'.context Q₀))
    (W : Potential k T)
variable (nF : PointRecovery.Corner.Normal a y w b)
    (nG : PointRecovery.Corner.Normal a' y' w' b')
set_option maxHeartbeats 1800000

include nF nG in
theorem actual_primitive_shift_on_supported31 (V : Subtype Q₀)
    (hV : r₀.carries ⟨C.twist W,C.contains S₀ W⟩ V)
    (splitL : Retracts V.val (PointRecovery.point C'.hb)) :
    ∃ V₀ : Subtype Q₀,
      ((PointRecovery.Morita.pair (k := k) (algebraMap k (R k I))
        (B.primitiveTwist C.hb (C.change W) (-1)) (C.twist W)) :
          PointRecovery.Morita.Table.{u,max u v,0} k Bool).Path
        (PointRecovery.Morita.pair (k := k) (algebraMap k (R k J₀)) V₀.val V.val) ∧
      ActualPrimitiveShift31 V₀.val (B'.primitive C'.hb) := by
  let O := C.change W
  let S := B.twistedSplit C.hb O (-1)
  have h₀ := S₀.retract S (C.contains S₀ W)
  let Z : Subtype P₀ := ⟨B.primitiveTwist C.hb O (-1),h₀⟩
  obtain ⟨Z',F'⟩ := framed_restrict (algebraMap k (R k I)) (algebraMap k (R k J₀))
    P₀ Q₀ r₀ hV Z
  have hz := twist_link B C.hb O (-1)
  have hB := primitive_local B C.hb C.ad nF C.clean.2
  have hB' := primitive_local B' C'.hb C'.ad nG C'.clean.2
  exact ⟨Z',F',compare_at_point_actualPrimitiveShift31 (I := J₀)
    (t := curvature C'.F) (T := Z'.val) (L := V.val) (K₀ := PointRecovery.point C'.hb)
    (P₀ := B'.primitive C'.hb) (U₀ := B.primitiveTwist C.hb O (-1))
    (V₀ := C.twist W) (W₀ := B.primitive C.hb)
    (algebraMap k (R k I)) S hz F' hB hB' splitL (B'.generated C'.hb)⟩

include nF nG in
theorem actual_primitive_shift_of_zero31
    (h : ∀ i : J₀, (r₀.center (C'.acting i)).val ⟨C.twist W,C.contains S₀ W⟩ = 0) :
    ∃ (V V₀ : Subtype Q₀), r₀.carries ⟨C.twist W,C.contains S₀ W⟩ V ∧
      ((PointRecovery.Morita.pair (k := k) (algebraMap k (R k I))
        (B.primitiveTwist C.hb (C.change W) (-1)) (C.twist W)) :
          PointRecovery.Morita.Table.{u,max u v,0} k Bool).Path
        (PointRecovery.Morita.pair (k := k) (algebraMap k (R k J₀)) V₀.val V.val) ∧
      ActualPrimitiveShift31 V₀.val (B'.primitive C'.hb) := by
  obtain ⟨V,hV,hL⟩ := C.carried_small C' r₀ ⟨C.twist W,C.contains S₀ W⟩ h
  obtain ⟨V₀,p,q⟩ := C.actual_primitive_shift_on_supported31 C' B B' S₀ r₀ W nF nG V hV hL
  exact ⟨V,V₀,hV,p,q⟩

#print axioms actual_primitive_shift_on_supported31
#print axioms actual_primitive_shift_of_zero31
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
