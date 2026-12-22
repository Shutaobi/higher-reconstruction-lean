import HigherReconstruction.PeifferCountPacket
import HigherReconstruction.HHBarKoszulPoint
/-! # Repacking countably descended Taylor outputs as the actual unfolded
Koszul coefficients at the new field. No power-series Hamel basis is
descended or identified across fields. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect
open scoped Classical
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w}
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
open FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalScalar
open DiagonalTower DiagonalClasses DiagonalEnriched
open Characteristic.K Characteristic.K.Axis.Residual
open Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open Characteristic.Unfold
variable {I : Type w} [Fintype I] [DecidableEq I] {b : I → P k I} {e : Bool}
  {m : Ops k A} {g₀ : A → ℤ} {F : Rows k I A}
set_option synthInstance.maxHeartbeats 200000

abbrev Basis (k I : Type*) [Field k] [Fintype I] := Label k I × ℤ

def encode (b : I → P k I) (e : Bool) (n : ℤ) :
    (model b e).c.X n →ₗ[k] Letters k (Basis k I) :=
  (target k I e n).subtype.comp (dg b e n).symm.toLinearMap

def decode (b : I → P k I) (e : Bool) (n : ℤ) :
    Letters k (Basis k I) →ₗ[k] Square.Flat k I :=
  (into b e n).comp ((value b e n).comp forget)

theorem encode_mem (n : ℤ) (x : (model b e).c.X n) :
    encode b e n x ∈ target k I e n := ((dg b e n).symm x).property

theorem encode_inj (b : I → P k I) (e : Bool) (n : ℤ) :
    Function.Injective (encode b e n) :=
  fun _ _ h => (dg b e n).symm.injective (Subtype.ext h)

theorem encode_onto (b : I → P k I) (e : Bool) (n : ℤ)
    {y : Letters k (Basis k I)} (hy : y ∈ target k I e n) :
    ∃ x, encode b e n x = y :=
  ⟨dg b e n ⟨y,hy⟩,congrArg Subtype.val ((dg b e n).symm_apply_apply ⟨y,hy⟩)⟩

theorem decode_encode (n : ℤ) (x : (model b e).c.X n) :
    decode b e n (encode b e n x) = into b e n x :=
  congrArg (into b e n) ((dg b e n).apply_symm_apply x)

theorem decode_inj (b : I → P k I) (e : Bool) (n : ℤ)
    {x y : Letters k (Basis k I)} (hx : x ∈ target k I e n) (hy : y ∈ target k I e n)
    (h : decode b e n x = decode b e n y) : x = y := by
  obtain ⟨u,rfl⟩ := encode_onto b e n hx
  obtain ⟨v,rfl⟩ := encode_onto b e n hy
  rw [decode_encode,decode_encode] at h
  rw [into_inj b e n h]

theorem encode_d (n : ℤ) (x : (model b e).c.X n) :
    encode b e (n+1) ((model b e).c.d n x) = unary (operations b e) (encode b e n x) :=
  d_symm b e n x

variable (t : Taylor b e g₀ m F)
def terms (w : List A) : Letters k (Basis k I) :=
  encode b e (degree g₀ w+1) (into_onto b _ (t.grade w)).choose

theorem terms_dec (w : List A) :
    decode b e (degree g₀ w+1) (terms t w) = F w := by
  rw [terms,decode_encode]
  exact (into_onto b _ (t.grade w)).choose_spec

theorem terms_mem (w : List A) : terms t w ∈ Fiber k (graded k I e) (degree g₀ w) := by
  have h : terms t w ∈ Fiber k (graded k I e) (degree g₀ w+1-1) := encode_mem _ _
  rwa [add_sub_cancel_right] at h

theorem terms_grade : Graded g₀ (graded k I e) (terms t) :=
  fun w _ => fiber_iff.mp (terms_mem t w)

theorem terms_empty : terms t [] = 0 := by
  apply decode_inj b e (degree g₀ []+1) (encode_mem _ _) (Submodule.zero_mem _)
  exact (terms_dec t []).trans (t.empty.trans (map_zero _).symm)

#print axioms encode_d
#print axioms terms_grade
#print axioms terms_empty

end HigherReconstruction.ContactDescent.Small.Bridge

