import HigherReconstruction.OddRoofPowerBlocks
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
set_option maxHeartbeats 800000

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
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

namespace Sym
open Equiv
variable {n : ℕ} {i j u₀ v₀ : Fin n} {π : Equiv.Perm (Fin n)}
  {d : Fin n → ℤ} {X : Fin n → Key I} {R : Table P}


namespace Power
variable {A V : Type} [AddCommGroup V] [Module k V]

namespace Slice
variable {a b : ℕ}

variable [CharZero k]

/-- The two-output map lands in the actual fixed pair space on every input
invariant, not just diagonal inputs. -/
theorem corestrict_fixed (R : Table P) (z : Inv k I n) :
    corestrict R n z.val ∈ Norm.fixedSpace (Norm.twist k (Arrays P)) := by
  let F := (corestrict R n).comp (Action.orbit (signed k I n))
  have h : (Norm.twist k (Arrays P)).comp F = F := by
    refine tensor_ext (k:=k) (A:=Key I) (V:=Norm.Two k (Arrays P)) (n:=n)
      (f:=(Norm.twist k (Arrays P)).comp F) (g:=F) ?_
    intro X
    have e : F (basisWord k X) = (Norm.rowTensor (average R) X).val := by
      rw [← corestrict_at]
      dsimp only [F,LinearMap.comp_apply]
      rw [orbit_word,polarized_sum]
    rw [LinearMap.comp_apply,e]
    exact (Norm.fixed_iff _ _).mp (Norm.rowTensor (average R) X).property
  have hz : z.val ∈ LinearMap.range (Action.orbit (signed k I n)) := by
    rw [Action.range_orbit]
    exact z.property
  obtain ⟨y,hy⟩ := hz
  rw [Norm.fixed_iff,← hy]
  exact LinearMap.congr_fun h y

abbrev Target (P : Palette k I) :=
  Norm.fixedSpace (k:=k) (V:=Norm.Two k (Arrays P)) (Norm.twist k (Arrays P))

def pairMap (R : Table P) (n : ℕ) :
    Inv k I n →ₗ[k] Target P :=
  ((corestrict R n).comp (Inv k I n).subtype).codRestrict
    (Target P) (fun z => corestrict_fixed R z)

theorem pairMap_at (R : Table P) (X : Fin n → Key I) :
    pairMap R n (polarized k X) = Norm.rowTensor (average R) X :=
  Subtype.ext (corestrict_at R X)

/-- LHS of the finite DG test from the first two deconcatenated components.
The unary product differential is separate from the zero-vertex Taylor row. -/
theorem lhs (R : Table P) (X : Fin n → Key I) :
    LHS (average R) X =
      dAt P .even (index (List.ofFn X)) (evaluate R n (polarized k X)) +
        Norm.Q₂ (Norm.cochain P) (Norm.cochain_symmetric P) (pairMap R n (polarized k X)) := by
  rw [evaluate_word,pairMap_at,Norm.LHS_Q₂]

theorem test_iff (hw : 1 < W) (R : Table P) (o : Weight.Labels I) :
    Test hw (average R) o ↔ ∀ {n : ℕ} (X : Fin n → Key I), (∀ i, 1 ≤ Weight.wt W (X i)) →
      dAt P .even (index (List.ofFn X)) (evaluate R n (polarized k X)) +
        Norm.Q₂ (Norm.cochain P) (Norm.cochain_symmetric P) (pairMap R n (polarized k X)) =
      orderedFaces X (inside hw (average R) o) := by
  simp only [Test,lhs,RHS_ordered]

#print axioms corestrict_fixed
#print axioms pairMap_at
#print axioms lhs
#print axioms test_iff
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
