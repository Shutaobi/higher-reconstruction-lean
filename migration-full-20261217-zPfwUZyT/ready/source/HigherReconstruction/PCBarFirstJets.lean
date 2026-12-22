import HigherReconstruction.PCBarOuterRightLaws
noncomputable section
namespace HigherReconstruction.PCTensor.Bar.First
open CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower
open CompletedBarAdicProducts CompletedBarBirthLimit
open PCTensor.Faces
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
variable {k R N M : Type u} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]

def termMap {A B : Type u} [CommRing A] [Algebra k A] [AddCommGroup B] [Module k B] [Module A B]
    [IsScalarTower k A B] (f : Module.End k B) (h : ∀ (a : A) (x : B), f (a • x) = a • f x) :=
  mapTerm (k:=k) (R:=A) (N:=B) (⟨AlgHom.id k A,f,h⟩ : Arrow k A A B B)

variable (I : Ideal R) (f : Module.End R N)

def ordinary (q : ℕ) : Module.End k (Two k R N M q) :=
  (termMap (f.restrictScalars k) (map_smul f) q).rTensor M

def stage (q n : ℕ) : Module.End k (Left k R N I q n) :=
  termMap (Outer.stageMap (k:=k) I f n) (Outer.stage_action I f n) q

theorem stage_down (q : ℕ) {m n : ℕ} (h : m ≤ n) (x : Left k R N I q n) :
    mapTerm (CompletedBarAdicTower.down k R N I h) q (stage I f q n x) =
      stage I f q m (mapTerm (CompletedBarAdicTower.down k R N I h) q x) := by
  induction q with
  | zero => exact Outer.stage_down I f h x
  | succ q ih =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x r =>
      simpa only [stage,termMap,mapTerm_tmul,AlgHom.id_apply] using
        congrArg (fun a => a ⊗ₜ[k] (CompletedBarAdicTower.down k R N I h).alg r) (ih x)

def stageTwo (q n : ℕ) : Module.End k (Left k R N I q n ⊗[k] ModuleQuot R M I n) :=
  (stage I f q n).rTensor _

def limit (q : ℕ) : Module.End k (TwoLimit k R N M I q) where
  toFun x := ⟨fun n => stageTwo I f q n (x.val n),by
    intro n
    change ((leftChart k R N I q).bond (moduleChart k R M I) n) (stageTwo I f q (n+1) (x.val (n+1))) = stageTwo I f q n (x.val n)
    rw [← x.property n]
    let t := x.val (n+1)
    change ((leftChart k R N I q).bond (moduleChart k R M I) n) (stageTwo I f q (n+1) t) = stageTwo I f q n (((leftChart k R N I q).bond (moduleChart k R M I) n) t)
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      change mapTerm (CompletedBarAdicTower.down k R N I (Nat.le_succ n)) q (stage I f q (n+1) x) ⊗ₜ[k] _ =
        stage I f q n (mapTerm (CompletedBarAdicTower.down k R N I (Nat.le_succ n)) q x) ⊗ₜ[k] _
      rw [stage_down]; rfl⟩
  map_add' x y := Subtype.ext (funext fun n => map_add (stageTwo I f q n) _ _)
  map_smul' c x := Subtype.ext (funext fun n => map_smul (stageTwo I f q n) c _)

def completed (q : ℕ) : Module.End k (TwoK k R N M I q) :=
  (twoEquiv k R N M I q).symm.toLinearMap.comp
    ((limit I f q).comp (twoEquiv k R N M I q).toLinearMap)

theorem completed_jet (q n : ℕ) (x : TwoK k R N M I q) :
    (twoEquiv k R N M I q (completed I f q x)).val n =
      stageTwo I f q n ((twoEquiv k R N M I q x).val n) := by
  change (twoEquiv k R N M I q ((twoEquiv k R N M I q).symm
    (limit I f q (twoEquiv k R N M I q x)))).val n = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem completed_continuous (q : ℕ) :
    @Continuous _ _ (fieldTop k R N M I q) (fieldTop k R N M I q) (completed I f q) := by
  rw [← tensorView_top k R N M I]
  exact point_factor _ _ _ fun n => ⟨n,stageTwo I f q n,completed_jet I f q n⟩

theorem commute (g : Module.End R M) (q : ℕ) (x : TwoK k R N M I q) :
    completed I f q (Outer.completed I g q x) =
      Outer.completed I g q (completed I f q x) := by
  apply (twoEquiv k R N M I q).injective
  apply Subtype.ext
  funext n
  rw [completed_jet,Outer.completed_jet,Outer.completed_jet,completed_jet]
  let t := (twoEquiv k R N M I q x).val n
  change stageTwo I f q n (Outer.stageTwo I g q n t) = Outer.stageTwo I g q n (stageTwo I f q n t)
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    change stage I f q n x ⊗ₜ[k] Outer.stageMap (k:=k) I g n y = _
    rfl

#print axioms completed_continuous
#print axioms commute
end HigherReconstruction.PCTensor.Bar.First

