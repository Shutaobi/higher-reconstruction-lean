import HigherReconstruction.OddRoofDRTaylorActualCore
import HigherReconstruction.OddRoofDRTaylorParity

/-! Proposed exact cut formula for the target-side composition on the
signed invariant Taylor coalgebra. Keeps the real unary/binary maps and
retains parity only on the right branch. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorTargetCut
open DiscChart TargetAction
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct Classical
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 170000
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W)
local notation "J" => SourcePair.SourceFixed k I W
local notation "A" => Mixed.Grade k I W 1
local notation "D" => TargetAction.Degree P W
local notation "F" => TaylorCanonicalCut.F T
local notation "L" => TaylorActualCore.left T

theorem relocate_F (n : ℕ) {a b : ℕ} (e : a=b) (z : J n) :
    TargetInvariant.relocateFixed D e (F n a z) = F n b z := by
  subst b
  apply Subtype.ext
  rw [TargetInvariant.relocateFixed_read,InvariantCut.relocate_refl]

theorem parity_F (n m : ℕ) (z : J n) :
    TargetInvariant.parityFixed D m (F n m z) =
      F n m (TargetInvariant.parityFixed A n z) := by
  have hp : TaylorParity.sourceParity (k:=k) (I:=I) (W:=W) (fun _ : Fin n => 1) =
      TargetCoUnary.parity (k:=k) A n := by
    apply Mixed.mixed_ext
    intro d x
    change TaylorParity.sourceParity (fun _ : Fin n => 1) (Mixed.pureInput _ d x) =
      TargetCoUnary.parity A n (TargetAction.pure A d x)
    rw [TaylorParity.sourceParity_at,TargetCoUnary.parity_at]
    rfl
  have he :=
    LinearMap.congr_fun (TaylorParity.mixed_parity (m:=m) T (fun _ : Fin n => 1)
      (fun _ => le_rfl)) z.val
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hp] at he
  apply Subtype.ext
  change TargetCoUnary.parity D m (F n m z).val =
    (F n m (TargetInvariant.parityFixed A n z)).val
  rw [TaylorCanonicalCut.F_read,TaylorCanonicalCut.F_read,
    SourceQuotient.invariant_factorial,SourceQuotient.invariant_factorial]
  change TargetCoUnary.parity D m (((Nat.factorial n:k)⁻¹) •
    Mixed.assemble T (fun _ : Fin n => 1) (fun _ => le_rfl) m z.val) =
    ((Nat.factorial n:k)⁻¹) • Mixed.assemble T (fun _ : Fin n => 1)
      (fun _ => le_rfl) m (TargetCoUnary.parity A n z.val)
  rw [map_smul,he]

theorem cut_target (n l r : ℕ) (z : J n) :
    InvariantCut.fixedCut D (L n (l+r) z) =
      ∑ a : Fin (n+1),
        (TensorProduct.map (L a.val l) (F (n-a.val) r)
            (TaylorCanonicalCut.cut n a z) +
         TensorProduct.map ((F a.val l).comp (TargetInvariant.parityFixed A a.val))
            (L (n-a.val) r) (TaylorCanonicalCut.cut n a z)) := by
  rw [TaylorActualCore.left,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,map_add,
    TargetInvariant.unaryFixed_deconcat,TargetInvariant.binaryFixed_deconcat]
  simp only [TargetInvariant.splitLeftFixed,TargetInvariant.splitRightFixed,LinearMap.comp_apply,
    relocate_F,TaylorCanonicalCut.deconcat,map_sum]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [TensorProduct.map_map]
  have h : (TargetInvariant.parityFixed D l).comp (F a.val l) =
      (F a.val l).comp (TargetInvariant.parityFixed A a.val) := by
    apply LinearMap.ext
    intro x
    exact parity_F T a.val l x
  rw [h]
  simp only [TaylorActualCore.left,TensorProduct.map_add_left,TensorProduct.map_add_right,
    LinearMap.add_apply,LinearMap.id_comp]
  abel

#print axioms parity_F
#print axioms cut_target
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorTargetCut
