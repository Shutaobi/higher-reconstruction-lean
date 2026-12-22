import HigherReconstruction.D5GeoGenericMatrix
import HigherReconstruction.D5GeoDiskGenerator

/-!
Wire the two rank calculations for the marked quotient.  Splitting is a
temporary interface *prior* to the simple-module calculation: it only
knows the scalar-extended algebra and a rank on its seven-dimensional
representation. Surface records the comparison and not its consequences.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K]

open Ordered Odd ResidueDual ResidueDual.Series
attribute [local instance] Ordered.scalars tower

open Transfer
open scoped TensorProduct
attribute [local instance] disk_finite fibre
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 960000

structure Splitting (c : K) where
  F : Type u
  [field : Field F]
  [alg : Algebra (Base K) F]
  inj : Function.Injective (algebraMap (Base K) F)
  M : Type u
  [add : AddCommGroup M]
  [moduleF : Module F M]
  [finite : Module.Finite F M]
  j : (F ⊗[Base K] Quot c) ≃ₐ[F] Module.End F M
  seven : Module.finrank F M=7
  two : Module.finrank F (LinearMap.range (j (1 ⊗ₜ[Base K] second c)))=2

attribute [local instance] Splitting.field Splitting.alg Splitting.add Splitting.moduleF Splitting.finite

variable {c : K} {W : Type u} [Ring W] [Algebra K W]

structure Surface (X : Fold K (Quot c) W) where
  P : Type u
  [ring : Ring P]
  [alg : Algebra K P]
  D : Diagram (0 : Weyl.Vec K) P
  presentation : Presented D
  hilbert : MOV.Hilbert D
  U : Type u
  [uring : Ring U]
  [ualg : Algebra K U]
  Y : Fold K P U
  ρ : Fold.Special X Y
  realization : ρ.Realizes (parameter c)
  h : Uˣ
  odd : h.val ∈ Y.B

attribute [local instance] Surface.ring Surface.alg Surface.uring Surface.ualg

variable {X : Fold K (Quot c) W} (s : Splitting c) (a : Surface X)
include s a

theorem generic_comparison :
    Fintype.card (build (separated c)).I=49 ∧ Module.Free (Base K) (MOV.out (Base K) (second c)) ∧
    Module.Free (Base K) (MOV.into (Base K) (second c)) ∧
    Odd.Row K (second c) ∧ GenericallyScalar K (second c) := by
  letI := Length.finite a.presentation
  obtain ⟨_,r,l,_⟩ := special_counts a.presentation a.hilbert
  obtain ⟨f,onto,ker,v,_⟩ := disk_special c a.presentation
  have e : f (second c)=a.D.E 1 := v 1
  apply GenericRank.consequences s.j (separated c) s.inj (second_square c) s.seven s.two f onto
  · intro x
    rw [ker]
    exact exists_congr fun y => eq_comm
  · rw [e]
    exact r
  · rw [e]
    exact l

theorem generator (ar : Odd.Dual X) :
    ∃ w : W, Nonempty (OddUnit X (second c) w) ∧
      X.B = X.sandwiches w ∧ Module.finrank K ((X.sandwiches w).map a.ρ.r.toLinearMap)=49 := by
  obtain ⟨rank,_,_,row,_⟩ := generic_comparison s a
  exact generator_with_rank a.presentation a.hilbert a.realization row rank.le a.h a.odd ar

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
