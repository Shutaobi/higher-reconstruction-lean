import HigherReconstruction.PaperJoins.Sec031OriginalFullPointFiniteHZero
import HigherReconstruction.PaperJoins.Sec031ActualHomotopyRetractHZeroCorner
import HigherReconstruction.PaperJoins.Sec031OriginalRawAnyLocalPrimitiveSameCanonicalCorner
import Mathlib.RingTheory.Nilpotent.Basic

/-! The printed "primitive" may be the actual primitive idempotent of
H^0 of the original raw K. The finite-variable endomorphism computation
makes the genuine summand H^0 finite-dimensional via the fixed
sandwich. The only literature input here is the ordinary finite-length
Fitting lemma, not a hypothesis that the particular primitive is local. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalDGA DiagonalClasses
universe u v w
variable {k : Type u} [Field k] {S : Type w}

/-- The standard Fitting decomposition on the right regular module of
the finite-dimensional H^0-algebra. Projection to the stable image of
left multiplication by a commutes with right multiplications, hence is
left multiplication by an idempotent e. If e is zero, a is nilpotent;
if e is one, a is a unit. This is the finite-algebra form of the usual
Krull--Schmidt/Fitting lemma, independent of the paper's reconstruction. -/
def FittingRegularInput31 (k : Type u) [Field k] : Prop :=
  ∀ (D : DiagonalDGA.Algebra.{u,v} k), FiniteDimensional k (H0 D) →
    ∀ a : H0 D, ∃ e : H0 D, e*e=e ∧ (e=0 → IsNilpotent a) ∧ (e=1 → IsUnit a)

theorem finiteTrivialIdempotentsLocal31
    {D : DiagonalDGA.Algebra.{u,v} k}
    (fit : FittingRegularInput31.{u,v} k)
    (fd : FiniteDimensional k (H0 D))
    (nt : (0 : H0 D) ≠ 1)
    (h : ∀ a : H0 D, a*a=a → a=0 ∨ a=1) : IsLocalRing (H0 D) := by
  letI : Nontrivial (H0 D) := ⟨0,1,nt⟩
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  obtain ⟨e,he,hn,hu⟩ := fit D fd a
  rcases h e he with hz | hs
  · exact .inr (hn hz).isUnit_one_sub
  · exact .inl (hu hs)

def PrimitiveSplit31 (L : Table.{u,v,w} k S) (U V : S) : Prop :=
  ∃ (x : L.Hom U V 0) (y : L.Hom V U 0),
    L.comp (zero_add 0) y x = L.ident U ∧
    PrimitiveIdempotent31 (show H0 (L.atLabel V) from L.comp (zero_add 0) x y)

theorem PrimitiveSplit31.retract {L : Table.{u,v,w} k S} {U V : S}
    (r : PrimitiveSplit31 L U V) : L.Split U V := by
  obtain ⟨x,y,h,_⟩ := r
  exact ⟨x,y,h⟩

/-- With Fitting applied to the finite actual corner, primitive alone
now gives the local condition, not vice versa. -/
theorem PrimitiveSplit31.localOfFinite {L : Table.{u,v,w} k S} {U V : S}
    (r : PrimitiveSplit31 L U V)
    (fit : FittingRegularInput31.{u,v} k)
    [FiniteDimensional k (H0 (L.atLabel V))] :
    IsLocalRing (H0 (L.atLabel U)) := by
  obtain ⟨x,y,h,hp⟩ := r
  have fd := L.actualHomotopyRetractHZeroFinite31 (U:=U) (V:=V) ⟨x,y,h⟩
  obtain ⟨nt,ht⟩ := L.actualPrimitiveRetractTrivialIdempotents31 x y h hp
  exact finiteTrivialIdempotentsLocal31 fit fd nt ht

#print axioms finiteTrivialIdempotentsLocal31
#print axioms PrimitiveSplit31.localOfFinite
end HigherReconstruction.PointRecovery.Morita.Table

namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
open FormalDiagonalHessian DiagonalEnriched DiagonalDGA DiagonalPowerBoxes
open PointRecovery PointRecovery.Morita
universe u v w
variable {k : Type u} [Field k] [CharZero k]
    {I : Type v} [Fintype I] [DecidableEq I] {J : Type w} [Fintype J]
    (A : Split k I J)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4800

omit [CharZero k] in
theorem originalRawPrimitiveIdempotentLocal31
    (U : Probe (R k I) (curvature A.potential))
    (r : (PointRecovery.Morita.pair (algebraMap k (R k I)) U
      (PointRecovery.point A.originalRawColumnsSplit31)).PrimitiveSplit31 false true)
    (fit : Table.FittingRegularInput31.{u,max u v} k) :
    IsLocalRing (H0 (Endk (algebraMap k (R k I)) U)) := by
  let L := PointRecovery.Morita.pair (algebraMap k (R k I)) U
    (PointRecovery.point A.originalRawColumnsSplit31)
  letI : FiniteDimensional k (H0 (L.atLabel true)) :=
    HExt.actualOriginalFullPointFiniteHZero31 A.originalRawColumnsSplit31
      ⟨A.originalRawColumnsAdapted31,A.originalRawColumnsOrigin31⟩
  exact Table.PrimitiveSplit31.localOfFinite r fit

theorem originalRawPrimitiveIdempotentEndComparison31
    (U : Probe (R k I) (curvature A.potential))
    (r : (PointRecovery.Morita.pair (algebraMap k (R k I)) U
      (PointRecovery.point A.originalRawColumnsSplit31)).PrimitiveSplit31 false true)
    (fit : Table.FittingRegularInput31.{u,max u v} k) :
    Zigzag (Endk (algebraMap k (R k I)) U) A.originalRawPrimitiveDGEnd31 :=
  A.originalRawLocalPrimitiveEndComparison31 U r.retract
    (A.originalRawPrimitiveIdempotentLocal31 U r fit)

#print axioms originalRawPrimitiveIdempotentLocal31
#print axioms originalRawPrimitiveIdempotentEndComparison31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
