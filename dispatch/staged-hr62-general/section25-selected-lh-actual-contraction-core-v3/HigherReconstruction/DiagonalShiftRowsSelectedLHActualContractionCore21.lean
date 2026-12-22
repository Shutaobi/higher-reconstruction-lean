import HigherReconstruction.DiagonalShiftRowsSelectedLHActualUnaryBar21
import HigherReconstruction.DiagonalShiftRowsNativeSelectedLHBarHomotopy21

/-! The actual cogenerator equality for the original signed tensor
contraction. No composability is presumed for arbitrary ambient words:
each of the three maps first factors through the same unary projection.
The signed identity on a native Hom block is C.deforms itself. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
  (S : ShiftRows D E T) (C : UnitSDR S)

local notation "ud" => unary (selectedLHUnaryDifferentialRows21 S)
local notation "uh" => unary (selectedLHHomotopyRows21 S C)
local notation "up" => unary (selectedLHProjectorRows21 S C)
local notation "BD" => selectedLHBarB121 S
local notation "BH" => selectedLHBarHomotopy21 S C
local notation "BP" => expand (selectedLHProjectorRows21 S C)

theorem selectedLHProjectorUnary_at21 (i j : Slot.{0}) (n : ℤ)
    (x : (Ch S i j).X n) :
    up (encode S i j n x) =
      encode S i j n (C.inc i j n (C.proj i j n x)) := by
  have e : (up).comp (linear S i j n) =
      (linear S i j n).comp ((C.inc i j n).comp (C.proj i j n)) := by
    apply (B S i j n).ext
    intro a
    simp only [LinearMap.comp_apply, linear_apply, encode_atom, unary_single,
      pos, selectedLHProjectorRows21]
  simpa only [LinearMap.comp_apply, linear_apply] using LinearMap.congr_fun e x

theorem selectedLHHomotopyUnary_at21 (i j : Slot.{0}) (n : ℤ)
    (x : (Ch S i j).X (n+1)) :
    uh (encode S i j (n+1) x) = encode S i j n (C.h i j n x) := by
  have e : (uh).comp (linear S i j (n+1)) = (linear S i j n).comp (C.h i j n) := by
    apply (B S i j (n+1)).ext
    intro a
    simp only [LinearMap.comp_apply, linear_apply, encode_atom, unary_single]
    simp [pos, selectedLHHomotopyRows21]
    have keep (m : ℤ) (eq : m = n) (e : n+1 = m+1)
        (v : (Ch S i j).X (n+1)) :
        encode S i j m (C.h i j m (e ▸ v)) = encode S i j n (C.h i j n v) := by
      subst m
      rfl
    exact keep (n+1-1) (by omega) (sub_add_cancel (n+1) (1 : ℤ)).symm (B S i j (n+1) a)
  simpa only [LinearMap.comp_apply, linear_apply] using LinearMap.congr_fun e x

theorem selectedLHBarProjector_core21 :
    corestrict.comp BP = (up).comp corestrict := by
  rw [corestrict_expand]
  exact selectedUnaryTaylor_core21 _ (fun _ _ _ => rfl)

theorem selectedLHBarHomotopy_unaryCore21 :
    corestrict.comp BH = (uh).comp corestrict := by
  rw [selectedLHBarHomotopy_core21]
  exact selectedUnaryTaylor_core21 _ (fun _ _ _ => rfl)

theorem selectedLHContractionUnary21 :
    (ud).comp uh + (uh).comp ud = up - LinearMap.id := by
  apply HHBarMap.ext_letter
  intro a
  rcases a with ⟨⟨i,j⟩,m,a⟩
  obtain ⟨n,hn⟩ : ∃ n : ℤ, m = n+1 := ⟨m-1,(sub_add_cancel m 1).symm⟩
  subst m
  have row (x : (Ch S i j).X (n+1)) :
      ud (uh (encode S i j (n+1) x)) + uh (ud (encode S i j (n+1) x)) =
        up (encode S i j (n+1) x) - encode S i j (n+1) x := by
    rw [selectedLHHomotopyUnary_at21, selectedLHUnaryDifferential_raw21,
      selectedLHUnaryDifferential_raw21, map_neg, selectedLHHomotopyUnary_at21,
      selectedLHProjectorUnary_at21]
    have e :
        -((Ch S i j).d n (C.h i j n x)) +
          -(C.h i j (n+1) ((Ch S i j).d (n+1) x)) =
            C.inc i j (n+1) (C.proj i j (n+1) x) - x := by
      rw [← neg_add, C.deforms, neg_sub]
    simpa only [← linear_apply, map_add, map_neg, map_sub] using
      congrArg (fun u => linear S i j (n+1) u) e
  simpa only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.id_apply, encode_atom] using row (B S i j (n+1) a)

theorem selectedLHContraction_core21 :
    corestrict.comp ((BD).comp BH + (BH).comp BD) =
      corestrict.comp (BP - LinearMap.id) := by
  have bh : corestrict.comp ((BD).comp BH) = ((ud).comp uh).comp corestrict := by
    rw [← LinearMap.comp_assoc, selectedLHBarB1_core21, LinearMap.comp_assoc,
      selectedLHBarHomotopy_unaryCore21, ← LinearMap.comp_assoc]
  have hb : corestrict.comp ((BH).comp BD) = ((uh).comp ud).comp corestrict := by
    rw [← LinearMap.comp_assoc, selectedLHBarHomotopy_unaryCore21, LinearMap.comp_assoc,
      selectedLHBarB1_core21, ← LinearMap.comp_assoc]
  have kp : corestrict.comp (BP - LinearMap.id) =
      (up - LinearMap.id).comp corestrict := by
    rw [LinearMap.comp_sub, selectedLHBarProjector_core21, LinearMap.comp_id,
      LinearMap.sub_comp, LinearMap.id_comp]
  rw [LinearMap.comp_add, bh, hb, ← LinearMap.add_comp, kp, selectedLHContractionUnary21]

#print axioms selectedLHProjectorUnary_at21
#print axioms selectedLHHomotopyUnary_at21
#print axioms selectedLHBarProjector_core21
#print axioms selectedLHBarHomotopy_unaryCore21
#print axioms selectedLHContractionUnary21
#print axioms selectedLHContraction_core21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
