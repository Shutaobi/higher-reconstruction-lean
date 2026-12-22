import HigherReconstruction.PCBarView
import HigherReconstruction.PCPairing

/-! R-linear maps of the terminal module act on the actual finite adic jets. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Bar.Outer
open CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower
open CompletedBarAdicProducts CompletedBarBirthLimit
open PCTensor.Faces
open scoped TensorProduct Classical
universe u
variable {k R N M : Type u} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (I : Ideal R) (f : M →ₗ[R] M)

def stageMap (n : ℕ) : Module.End k (ModuleQuot R M I n) :=
  ((ModulePower R M I n).mapQ (ModulePower R M I n) f (Pairing.preserves_power I f n)).restrictScalars k

@[simp] theorem stageMap_mk (n : ℕ) (x : M) :
    stageMap (k:=k) I f n (moduleMk k R M I n x) = moduleMk k R M I n (f x) := rfl

theorem stage_action (n : ℕ) (r : RingQuot R I n) (x : ModuleQuot R M I n) :
    stageMap (k:=k) I f n (r • x) = r • stageMap (k:=k) I f n x := by
  obtain ⟨a,rfl⟩ := ringMk_surj k R I n r
  obtain ⟨y,rfl⟩ := moduleMk_surj k R M I n x
  rw [← mk_action,stageMap_mk,map_smul,stageMap_mk,mk_action]

theorem stage_down {m n : ℕ} (h : m ≤ n) (x : ModuleQuot R M I n) :
    moduleDown k R M I h (stageMap (k:=k) I f n x) =
      stageMap (k:=k) I f m (moduleDown k R M I h x) := by
  obtain ⟨y,rfl⟩ := moduleMk_surj k R M I n x
  simp only [stageMap_mk,moduleDown_mk]

def stageTwo (q n : ℕ) :
    Module.End k (Left k R N I q n ⊗[k] ModuleQuot R M I n) :=
  (stageMap (k:=k) I f n).lTensor (Left k R N I q n)

theorem stageTwo_down (q n : ℕ) (x : Left k R N I q (n+1) ⊗[k] ModuleQuot R M I (n+1)) :
    (leftChart k R N I q).bond (moduleChart k R M I) n (stageTwo (N:=N) I f q (n+1) x) =
      stageTwo (N:=N) I f q n ((leftChart k R N I q).bond (moduleChart k R M I) n x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a b =>
    change mapTerm (CompletedBarAdicTower.down k R N I (Nat.le_succ n)) q a ⊗ₜ[k]
        moduleDown k R M I (Nat.le_succ n) (stageMap (k:=k) I f (n+1) b) =
      mapTerm (CompletedBarAdicTower.down k R N I (Nat.le_succ n)) q a ⊗ₜ[k]
        stageMap (k:=k) I f n (moduleDown k R M I (Nat.le_succ n) b)
    rw [stage_down]

def limit (q : ℕ) : Module.End k (TwoLimit k R N M I q) where
  toFun x := ⟨fun n => stageTwo (N:=N) I f q n (x.val n),by
    intro n
    rw [stageTwo_down,x.property n]⟩
  map_add' x y := Subtype.ext (funext fun n => map_add (stageTwo (N:=N) I f q n) _ _)
  map_smul' c x := Subtype.ext (funext fun n => map_smul (stageTwo (N:=N) I f q n) c _)

theorem limit_continuous (q : ℕ) :
    @Continuous _ _ (levelTop k R N M I q) (levelTop k R N M I q) (limit (N:=N) I f q) :=
  point_factor _ _ _ fun n => ⟨n,stageTwo (N:=N) I f q n,fun _ => rfl⟩

#print axioms stage_down
#print axioms limit_continuous
end HigherReconstruction.PCTensor.Bar.Outer

