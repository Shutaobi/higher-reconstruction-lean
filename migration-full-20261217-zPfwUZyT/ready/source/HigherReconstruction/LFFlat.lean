import HigherReconstruction.LDOriginal
import HigherReconstruction.LEUnit
import HigherReconstruction.PeifferCountDetection

/-! The ordinary Koszul coordinate map forgets degree. It detects
equality only in a fixed integer fibre; we do not use global injectivity. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Native
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open Characteristic.K Characteristic.K.Axis.Residual PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor HHPrimitive.Anchor.Local HHBarMap.DGSide
open scoped Classical
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 46000
set_option maxRecDepth 2500
variable {k I : Type} [Field k] [Fintype I] {A : Type} {g : A → ℤ} {m : Ops k A}
  {b : I → P k I} {F : Rows k I A}
local notation "X" => (Assemble.dg (HExt.model b false))
local notation "Z" => (HExt.model b false)

def flatMap (b : I → P k I) : (Assemble.dg (HExt.model b false)).T →ₗ[k] Square.Flat k I :=
  Assemble.fold _ (into b false)

theorem read_put (i : ℤ) (x : (Z).c.X i) :
    flatMap b (Assemble.put Z i x) = into b false i x :=
  Assemble.fold_put Z (into b false) i x

theorem detect {i : ℤ} {x y : (X).T} (hx : x ∈ (X).W i) (hy : y ∈ (X).W i)
    (h : flatMap b x = flatMap b y) : x = y := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  rw [read_put,read_put] at h
  exact congrArg _ (into_inj b false i h)

theorem read_unit : flatMap b 1 = (1,0) :=
  (read_put 0 (Z).u).trans (into_unit b false)

theorem read_d {i : ℤ} {x : (X).T} (hx : x ∈ (X).W i) :
    flatMap b ((X).d x) = Square.diff b (flatMap b x) := by
  obtain ⟨v,rfl⟩ := hx
  change flatMap b (Assemble.d Z (Assemble.put Z i v)) = _
  rw [Assemble.d_put,read_put,read_put,into_diff]

attribute [local instance] Assemble.ring Assemble.alg

theorem read_prod {i j : ℤ} {x y : (X).T} (hx : x ∈ (X).W i) (hy : y ∈ (X).W j) :
    flatMap b (x*y) = Square.product (flatMap b x) (flatMap b y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  have eq : (Assemble.put Z i u : (X).T) * Assemble.put Z j v =
      Assemble.put Z (i+j) ((Z).m rfl u v) := Assemble.put_prod Z rfl u v
  rw [eq,read_put,read_put,read_put,into_mul]

#print axioms flatMap
#print axioms read_put
#print axioms detect
#print axioms read_unit
#print axioms read_d
#print axioms read_prod
end HigherReconstruction.ContactDescent.Small.Native
end
