import HigherReconstruction.LCCourse

/-! One original split and its *given* contraction on every integer degree.
The class carried into an anchor is explicitly the class of this section. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries BarTriangular BarVariation BarCoderivation
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open DiagonalEnriched DiagonalClasses
open Characteristic.K Characteristic.K.Axis.Residual
open PointRecovery.Morita HHPrimitive HHPrimitive.Anchor
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 4800
variable {k I : Type} [Field k] [Fintype I] {J : ℤ → Type} [∀ n, Fintype (J n)]
  {b : I → P k I}

structure SplitRecord (b : I → P k I) (J : ℤ → Type) [∀ n, Fintype (J n)] where
  f : P k I
  split : Splits f b
  clean : ∀ i, constantCoeff (b i) = 0
  m : Ops k (Sigma J)
  minimal : Minimal (susp J) m
  out : Rows k I (Sigma J)
  t : Taylor b false (susp J) m out
  D : SideData.ChosenContraction b out
  u : J 0
  unital : UnitRows (⟨0,u⟩ : Sigma J) out

namespace SplitRecord
variable (A : SplitRecord b J)
local notation "Z" => Assemble.dg (HExt.model b false)

def original : SideData k I false J := A.D.side A.f A.clean

theorem full : A.original.FullValid A.m ∧ UnitRows (⟨0,A.u⟩ : Sigma J) A.original.out :=
  A.D.full_unit A.f A.clean A.split A.t A.minimal _ A.unital

def frame (live : Nontrivial (COS.H Z 0)) : Frame (⟨Z,live⟩ : Live k) :=
  A.D.outer A.t A.minimal live A.u

def value (n : ℤ) (j : J n) : COS.H Z n :=
  Assemble.grade (HExt.model b false) n (cls (SideData.KoszulC b) n (A.D.sec n (Pi.single j 1)))

theorem read (live : Nontrivial (COS.H Z 0)) (n : ℤ) (j : J n) :
    (A.frame live).mark (Finsupp.single (⟨n,j⟩ : Sigma J) 1) =
      DFinsupp.single n (A.value n j) :=
  A.D.outer_single A.t A.minimal n j

theorem read_unit (live : Nontrivial (COS.H Z 0)) :
    (A.frame live).mark (Finsupp.single (⟨0,A.u⟩ : Sigma J) 1) =
      DFinsupp.single 0 (Periodic.cls Z 0 (Periodic.unitCy Z)) :=
  A.D.outer_unit A.t A.minimal A.u A.unital

#print axioms SplitRecord
#print axioms original
#print axioms full
#print axioms frame
#print axioms value
#print axioms read
#print axioms read_unit
end SplitRecord
end HigherReconstruction.ContactDescent.Small
end
