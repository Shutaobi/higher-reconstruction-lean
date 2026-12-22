import HigherReconstruction.OddRoofDRLiteralSourceCut
import HigherReconstruction.OddRoofDRLiteralTaylorLift
import HigherReconstruction.OddRoofDRIndexedTaylorFaithful

/-! Injectivity of the actual positive Taylor diagonals from the singleton.
The cut used here is the actual signed normalized source cut. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
open DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open Homogeneous.Collector Homogeneous.Collector.TargetInvariant.SumLength
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 230000
set_option synthInstance.maxHeartbeats 60000

/- The field-module structure already supplies additive inverses. Build
the two additive groups abstractly once, rather than having the kernel
compare the two large concrete tensor-module instance trees directly. -/
section
variable {k : Type} [Field k]
variable (E G : ℕ → Type)
  [∀ n, AddCommMonoid (E n)] [∀ n, AddCommMonoid (G n)]
  [∀ n, Module k (E n)] [∀ n, Module k (G n)]
  (C : ∀ n (a : Fin (n+1)), E n →ₗ[k] (E a.val ⊗[k] E (n-a.val)))
  (F : ∀ n m, E n →ₗ[k] G m)
  (D : ∀ l r : ℕ, G (l+r) →ₗ[k] (G l ⊗[k] G r))
  (short : ∀ n m, n<m → F n m=0)
  (split : ∀ n l r (x : E n), D l r (F n (l+r) x) =
    ∑ a : Fin (n+1), TensorProduct.map (F a.val l) (F (n-a.val) r) (C n a x))

include short split in
private theorem diagonal_via_modules (hc : ∀ n a, Function.Injective (C n a))
    (h₁ : Function.Injective (F 1 1)) (n : ℕ) :
    Function.Injective (F (n+1) (n+1)) := by
  letI : ∀ n, AddCommGroup (E n) := fun _ => Module.addCommMonoidToAddCommGroup k
  letI : ∀ n, AddCommGroup (G n) := fun _ => Module.addCommMonoidToAddCommGroup k
  exact IndexedTensor.diagonal_faithful (k:=k) E G C F D short split hc h₁ n
end

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {W : ℕ} (P : Palette k I)
local notation "E₀" => sourceFamily k I W
local notation "G₀" => InvariantCut.fixed (k:=k) (TargetAction.Degree P W)
local notation "C₀" => TaylorCanonicalCut.cut (k:=k) (I:=I) (W:=W)

theorem canonical_diagonal_injective (T : Series P W)
    (h : Function.Injective (TaylorCanonicalCut.F T 1 1)) (n : ℕ) :
    Function.Injective (TaylorCanonicalCut.F T (n+1) (n+1)) :=
  diagonal_via_modules (k:=k) E₀ (fun m => ↥(G₀ m)) C₀
    (TaylorCanonicalCut.F T) (fixedFamily P W) (TaylorActualCore.no_long T)
    (TaylorCanonicalCut.deconcat T)
    (TaylorCanonicalCut.source_cut_injective (k:=k) (I:=I) (W:=W)) h n

#print axioms canonical_diagonal_injective
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
end
