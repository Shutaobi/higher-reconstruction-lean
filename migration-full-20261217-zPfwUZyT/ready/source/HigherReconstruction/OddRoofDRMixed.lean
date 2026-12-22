import HigherReconstruction.OddRoofDRCollectBlocks
import Mathlib.LinearAlgebra.Multilinear.DFinsupp

/-! Actual direct-sum assembly of all homogeneous input tuples, with
one independent positive weight bound for each slot. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 50000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded

namespace Stage
namespace Shift
namespace Homogeneous
namespace Mixed

open scoped DirectSum
open Collector (Out component core)
open Grid.Sym (inversions)

section Lift
variable {J : Type*} [DecidableEq J] [Fintype J]
  {B : J → Type*} [∀ i, DecidableEq (B i)]
  {M : ∀ i, B i → Type*} [∀ i d, AddCommMonoid (M i d)] [∀ i d, Module k (M i d)]
  {Z : Type*} [AddCommMonoid Z] [Module k Z]

omit [Fintype I] [DecidableEq I] [CharZero k] in
def glue (f : ∀ d : ∀ i, B i, MultilinearMap k (fun i => M i (d i)) Z) :
    MultilinearMap k (fun i => ⨁ d : B i, M i d) Z := by
  exact (DirectSum.toModule k (∀ i, B i) Z (fun _ => LinearMap.id)).compMultilinearMap
    (MultilinearMap.dfinsuppFamily f)

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem glue_at (f : ∀ d : ∀ i, B i, MultilinearMap k (fun i => M i (d i)) Z)
    (d : ∀ i, B i) (x : ∀ i, M i (d i)) :
    glue f (fun i => DirectSum.lof k (B i) (M i) (d i) (x i)) = f d x := by
  let S := DirectSum.toModule k (∀ i, B i) Z (fun _ => LinearMap.id)
  change S (MultilinearMap.dfinsuppFamily f (fun i => DFinsupp.single (d i) (x i))) = f d x
  calc
    _ = S (DFinsupp.single d (f d x)) :=
      congrArg S (MultilinearMap.dfinsuppFamily_single f d x)
    _ = _ :=
      DirectSum.toModule_lof (φ:=fun _ : (∀ i, B i) => (LinearMap.id : Z →ₗ[k] Z)) k d (f d x)

omit [Fintype I] [DecidableEq I] [CharZero k] [DecidableEq J] in
theorem glue_ext {f g : MultilinearMap k (fun i => ⨁ d : B i, M i d) Z}
    (h : ∀ (d : ∀ i, B i) (x : ∀ i, M i (d i)),
      f (fun i => DirectSum.lof k (B i) (M i) (d i) (x i)) =
        g (fun i => DirectSum.lof k (B i) (M i) (d i) (x i))) : f=g := by
  apply MultilinearMap.dfinsupp_ext
  intro d
  apply MultilinearMap.ext
  intro x
  exact h d x
end Lift

abbrev Grade (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (r p : ℤ) :=
  ↥(Weight.space k I W (p+1) r)

abbrev Graded (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (r : ℤ) :=
  ⨁ p : ℤ, Grade k I W r p

def includeGrade (r p : ℤ) : Grade k I W r p →ₗ[k] Graded k I W r :=
  DirectSum.lof k ℤ (Grade k I W r) p

variable {n : ℕ} (T : Series P W) (rate : Fin n → ℤ) (hr : ∀ i, 1 ≤ rate i)

abbrev sourceTensor (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (rate : Fin n → ℤ) :=
  ⨂[k] i, Graded k I W (rate i)

def fold (m : ℕ) : MultilinearMap k (fun i => Graded k I W (rate i))
    (⨂[k] (_ : Fin m), Out P W) :=
  glue (fun d => (component T d rate hr m).compMultilinearMap (PiTensorProduct.tprod k))

def assemble (m : ℕ) : sourceTensor k I W rate →ₗ[k] ⨂[k] (_ : Fin m), Out P W :=
  PiTensorProduct.lift (fold T rate hr m)

def pureInput (d : Fin n → ℤ) (x : ∀ i, Piece k I W d rate i) :
    sourceTensor k I W rate :=
  PiTensorProduct.tprod k (fun i => includeGrade (rate i) (d i) (x i))

omit [CharZero k] in
theorem assemble_at (m : ℕ) (d : Fin n → ℤ) (x : ∀ i, Piece k I W d rate i) :
    assemble T rate hr m (pureInput rate d x) =
      component T d rate hr m (PiTensorProduct.tprod k x) := by
  rw [assemble,pureInput,PiTensorProduct.lift.tprod,fold]
  exact glue_at (M:=fun i e => Grade k I W (rate i) e) (fun e : Fin n → ℤ =>
    (component T e rate hr m).compMultilinearMap (PiTensorProduct.tprod k)) d x

omit [Fintype I] [CharZero k] in
theorem mixed_ext {Z : Type} [AddCommMonoid Z] [Module k Z]
    {L M : sourceTensor k I W rate →ₗ[k] Z}
    (h : ∀ (d : Fin n → ℤ) (x : ∀ i, Piece k I W d rate i),
      L (pureInput rate d x) = M (pureInput rate d x)) : L=M := by
  apply PiTensorProduct.ext
  apply glue_ext
  intro d x
  exact h d x

omit [CharZero k] in
theorem no_long (m : ℕ) (h : n < m) : assemble T rate hr m = 0 := by
  apply mixed_ext
  intro d x
  rw [assemble_at,Collector.empty T d rate hr h]
  rfl

def totalTaylor : sourceTensor k I W rate →ₗ[k] Arrays P :=
  PiTensorProduct.lift (glue (fun d => multilinear T d rate hr))

omit [CharZero k] in
theorem totalTaylor_at (d : Fin n → ℤ) (x : ∀ i, Piece k I W d rate i) :
    totalTaylor T rate hr (pureInput rate d x) = eval T (words d rate x) := by
  rw [totalTaylor,pureInput,PiTensorProduct.lift.tprod]
  exact glue_at (k:=k) (B:=fun _ : Fin n => ℤ) (M:=fun i e => Grade k I W (rate i) e) (Z:=Arrays P)
    (fun e : Fin n → ℤ => multilinear T e rate hr) d x

theorem assemble_core (h : Swap T)
    (hn : 0<n) :
    (core (P:=P) (W:=W)).comp (assemble T rate hr 1) = totalTaylor T rate hr := by
  apply mixed_ext
  intro d x
  rw [LinearMap.comp_apply,assemble_at,totalTaylor_at]
  exact Collector.exact_core T d rate hr h hn x

#print axioms glue
#print axioms glue_at
#print axioms glue_ext
#print axioms assemble_at
#print axioms mixed_ext
#print axioms no_long
#print axioms totalTaylor_at
#print axioms assemble_core
end Mixed
end Homogeneous
end Shift
end Stage
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
end
