import HigherReconstruction.PeifferCountLift
import HigherReconstruction.PeifferCountFiber
/-! # On every integer fibre the unary term is exactly the former map on cocycles. -/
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
variable {J : ℤ → Type} [∀ n, Fintype (J n)]
    {μ : Ops k (Sigma J)} {G : Rows k I (Sigma J)}
    (t : Taylor b e (susp J) μ G) (hm : Minimal (susp J) μ)

def cyclesOf (n : ℤ) : (J n → k) →ₗ[k] cycles (model b e).c n :=
  family fun j => (t.cycle_exists hm n j).choose

theorem cycles_cls (n : ℤ) (a : J n → k) :
    cls (model b e).c n (cyclesOf t hm n a) = t.onClasses hm n a := by
  change cls (model b e).c n (∑ j, a j • (t.cycle_exists hm n j).choose) = _
  rw [map_sum]
  simp only [map_smul]
  rfl

omit [∀ n, Fintype (J n)] in
theorem singleton (n : ℤ) (j : J n) :
    terms t [⟨n,j⟩] = encode b e n (t.cycle_exists hm n j).choose.val := by
  have p : degree (susp J) [⟨n,j⟩] = n-1 := by simp [degree,susp]
  have o := terms_mem t [⟨n,j⟩]
  rw [p] at o
  apply decode_inj b e n o (encode_mem _ _)
  have h := terms_dec t [⟨n,j⟩]
  rw [p,sub_add_cancel] at h
  rw [decode_encode,(t.cycle_exists hm n j).choose_spec]
  exact h

theorem sent (n : ℤ) (a : J n → k) :
    unary (terms t) (send n a) = encode b e n (cyclesOf t hm n a).val := by
  change unary (terms t) (∑ j, a j • Finsupp.single (Sigma.mk n j : Sigma J) (1:k)) =
    encode b e n ((cycles (model b e).c n).subtype
      (∑ j, a j • (t.cycle_exists hm n j).choose))
  simp only [map_sum,map_smul,unary_single,singleton t hm]
  rfl

#print axioms sent
#print axioms cycles_cls

end HigherReconstruction.ContactDescent.Small.Bridge

