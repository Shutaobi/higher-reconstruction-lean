import HigherReconstruction.HHBCSourceCut
import HigherReconstruction.OddRoofDRSourceQuotient
import HigherReconstruction.OddRoofDRInvariantExtremes
import HigherReconstruction.HHBCSourceCalibration

/-! The exact Taylor coproduct formula after the source factorial is
placed on the fixed input; there is no normalization of the target. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 170000
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorFixedSplit
open Finset DiscChart TargetAction
open CutFactor (leftAt rightAt)
open Grid.Sym
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open Grid.Sym.Power.Slice (Cuts)
open scoped TensorProduct DirectSum Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {P : Palette k I}
  {W n : ℕ} (T : Series P W)

local notation "S" => SourcePair.S k I W 1
local notation "J" => SourcePair.SourceFixed k I W
local notation "A" => Mixed.Grade k I W 1
local notation "F" => SourceQuotient.fromInvariant T 1 (by norm_num)
local notation "G" => Mixed.assemble T (fun _ => (1 : ℤ)) (fun _ => by norm_num)

theorem orbit_read (q : ℕ) :
    ((FixedRange.fixed P W q).subtype.comp (F q)).comp
      (SourcePair.sourceOrbit (k:=k) (I:=I) (W:=W) n) = G q := by
  apply LinearMap.ext
  intro x
  change (F q (SourcePair.sourceOrbit n x)).val = G q x
  exact congrArg Subtype.val (invariant_sourceOrbit T n q x)

def moveInput (a : Fin (n+1)) : S n ≃ₗ[k] S (a.val+(n-a.val)) :=
  PiTensorProduct.reindex k (fun _ : Fin n => TargetAction.Graded A)
    (finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt))).symm

def readCut (l r : ℕ) (a : Fin (n+1)) (τ : Cuts a.val (n-a.val)) :
    S n →ₗ[k] CutFactor.OutPair (P:=P) (W:=W) l r :=
  (TensorProduct.map (G l) (G r)).comp ((SourcePair.split 1 a.val (n-a.val)).toLinearMap.comp
    ((TargetAction.act (k:=k) A τ.val).comp (moveInput (k:=k) (I:=I) (W:=W) a).toLinearMap))

omit [CharZero k] in
theorem readCut_at (l r : ℕ) (a : Fin (n+1)) (τ : Cuts a.val (n-a.val))
    (d : Fin n → ℤ) (x : ∀ i, A (d i)) :
    readCut T l r a τ (pure A d x) =
      CutFactor.shuffleSign k d a τ •
        (component T (d ∘ leftAt a τ) (fun _ => 1) (fun _ => by norm_num) l
           (PiTensorProduct.tprod k (fun i => x (leftAt a τ i))) ⊗ₜ[k]
         component T (d ∘ rightAt a τ) (fun _ => 1) (fun _ => by norm_num) r
           (PiTensorProduct.tprod k (fun i => x (rightAt a τ i)))) := by
  let e : Fin (a.val+(n-a.val)) ≃ Fin n :=
     finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt))
  have h : moveInput (k:=k) (I:=I) (W:=W) a (pure A d x) =
      pure A (d ∘ e) (fun i => x (e i)) :=
    PiTensorProduct.reindex_tprod e.symm (fun i => letter A (d i) (x i))
  simp only [readCut,LinearMap.comp_apply,LinearEquiv.coe_coe,h,TargetAction.act_at,map_smul,
    SourcePair.split_pure,TensorProduct.map_tmul,CutFactor.shuffleSign]
  congr 1
  apply congrArg₂ (fun u v => u ⊗ₜ[k] v)
  · change Mixed.assemble T _ _ l (Mixed.pureInput _ (d ∘ leftAt a τ)
          (fun i => x (leftAt a τ i))) = _
    exact Mixed.assemble_at T _ _ l _ _
  · change Mixed.assemble T _ _ r (Mixed.pureInput _ (d ∘ rightAt a τ)
          (fun i => x (rightAt a τ i))) = _
    exact Mixed.assemble_at T _ _ r _ _

omit [CharZero k] in
theorem unshuffle (l r : ℕ) :
    CutFactor.mixedCoproduct T (fun _ : Fin n => 1) (fun _ => by norm_num) l r =
      ∑ a : Fin (n+1), ∑ τ : Cuts a.val (n-a.val), readCut T l r a τ := by
  apply Mixed.mixed_ext
  intro d x
  change CutFactor.mixedCoproduct T _ _ l r (Mixed.pureInput _ d x) = _
  simp only [CutFactor.mixedCoproduct_at,CutFactor.cutCoproduct_at,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro τ _
  exact (readCut_at T l r a τ d x).symm

/-- Reindexing an invariant and then forgetting invariance is exactly the
reindexing of its actual ordered tensor. -/
def castFixed {m n : ℕ} (e : n=m) (x : J m) : J n := e.symm ▸ x

omit [CharZero k] [Fintype I] in
theorem castFixed_read {m n : ℕ} (e : n=m) (x : J m) :
    (castFixed e x).val =
      PiTensorProduct.reindex k (fun _ : Fin m => TargetAction.Graded A)
        (finCongr e).symm x.val := by
  subst m
  change x.val = InvariantCut.relocate A (rfl : n=n) x.val
  exact (InvariantCut.relocate_refl A x.val).symm

def readFixedCut (l r : ℕ) (a : Fin (n+1)) (x : J n) : CutFactor.OutPair (P:=P) (W:=W) l r :=
  TensorProduct.map
    ((FixedRange.fixed P W l).subtype.comp
      (SourceQuotient.fromInvariant (n:=a.val) T 1 (by norm_num) l))
    ((FixedRange.fixed P W r).subtype.comp
      (SourceQuotient.fromInvariant (n:=n-a.val) T 1 (by norm_num) r))
    (SourcePair.fixedCut (castFixed (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt)) x))

theorem readFixedCut_eq (l r : ℕ) (a : Fin (n+1)) (x : J n) :
    readFixedCut T l r a x =
      ((Nat.factorial n:k)⁻¹) • ∑ τ : Cuts a.val (n-a.val), readCut T l r a τ x.val := by
  have e := congrArg Nat.factorial (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt))
  simp only [readFixedCut,SourcePair.fixedCut,LinearMap.comp_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,map_smul,map_sum,Submodule.subtype_apply,castFixed_read,e]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  let u := (SourcePair.split 1 a.val (n-a.val)).toLinearMap
    (TargetAction.act (k:=k) A τ.val ((moveInput (k:=k) (I:=I) (W:=W) a) x.val))
  let L := (FixedRange.fixed P W l).subtype.comp
    (SourceQuotient.fromInvariant (n:=a.val) T 1 (by norm_num) l)
  let R := (FixedRange.fixed P W r).subtype.comp
    (SourceQuotient.fromInvariant (n:=n-a.val) T 1 (by norm_num) r)
  change TensorProduct.map L R
    (TensorProduct.map (SourcePair.sourceOrbit a.val) (SourcePair.sourceOrbit (n-a.val)) u)
    = TensorProduct.map (G l) (G r) u
  calc
    _ = TensorProduct.map (L.comp (SourcePair.sourceOrbit a.val))
          (R.comp (SourcePair.sourceOrbit (n-a.val))) u :=
      TensorProduct.map_map L R (SourcePair.sourceOrbit a.val)
        (SourcePair.sourceOrbit (n-a.val)) u
    _ = _ := by
      unfold L R
      rw [orbit_read,orbit_read]

/-- The normalized Taylor coproduct, in actual ordered target tensors and
with both source factors fixed. This holds for every pair of output
arities, including the empty factors. -/
theorem normalized_split_read (l r : ℕ) (x : J n) :
    OrderedSplit.out P W l r ((F (l+r) x).val) =
      ∑ a : Fin (n+1), readFixedCut T l r a x := by
  rw [SourceQuotient.invariant_factorial]
  change OrderedSplit.out P W l r (((Nat.factorial n:k)⁻¹) • G (l+r) x.val) = _
  rw [map_smul]
  have h := LinearMap.congr_fun
    (CutFactor.mixed_finite_coproduct T (fun _ : Fin n => 1) (fun _ => by norm_num) l r) x.val
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,unshuffle] at h
  rw [h]
  simp only [LinearMap.sum_apply,Finset.smul_sum,readFixedCut_eq]

#print axioms orbit_read
#print axioms readCut_at
#print axioms unshuffle
#print axioms normalized_split_read
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorFixedSplit
