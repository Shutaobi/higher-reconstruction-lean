import HigherReconstruction.HRFormsWindow
import HigherReconstruction.HRFormsTower

/-! Actual weight completion of the selected angular Taylor series.
The systems below are the original Weight.window and normalized
Hochschild quotients. The transition law is the proved win_drop.
No analytic extension data or convergence postulate is introduced. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W r m b n l : ℕ}
variable (T : Series P W) (p e : Fin r → ℤ) (h : 0<r)

abbrev vectors (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ) : Tower k where
  G m := Weight.Trunc k I W (d+1) m
  down _ _ h := Weight.drop h

abbrev arrays (P : Palette k I) (W : ℕ) (d : ℤ) : Tower k where
  G m := Trunc P .even (W:ℤ) (d+1) m
  down _ _ h := Submodule.factor (layer_mono P (j:=.even) (M:=(W:ℤ)) (p:=d+1) h)

def coded : HRForms.Row k r where
  source i := vectors k I W (p i)
  target := arrays P W (∑ i, p i)
  raw := win T p h
  lower hm := win_drop T p h hm

#print axioms coded

theorem coded_original (x : ∀ i, Full k I W p i) (m : ℕ) :
    (coded T p h).raw m (fun i => Weight.window k I W (p i+1) m (x i)) =
      outCut T p h m x := win_at T p h x

#print axioms coded_original

theorem positive_eval (x : ∀ i, Full k I W p i) :
    (positive T p h x).val = eval T (List.ofFn fun i => (p i,(x i).val)) := rfl

#print axioms positive_eval

theorem completed_pure (x : ∀ i, Full k I W p i) (a : ∀ i, piece k n (e i)) (m : ℕ) :
    let F := coded T p h
    (F.complete p e n (fun i => (F.source i).pureSection
      (fun b => Weight.window k I W (p i+1) b (x i)) (fun _ _ _ => rfl) (a i))).val m =
      HRForms.atom (B:=F.target.G m) p e (outCut T p h m x) (fun i => (a i).val) := by
  intro F
  have t := F.complete_pure p e (fun i b => Weight.window k I W (p i+1) b (x i))
    (fun _ _ _ _ => rfl) a m
  exact t.trans (congrArg (fun z : F.target.G m => HRForms.atom p e z (fun i => (a i).val))
    (coded_original T p h x m))

#print axioms completed_pure
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
