import HigherReconstruction.PaperJoins.Sec033ActualRelativeImageLocusAllDimensions

/-! Exact completed relative tensor limits and their image in the native
ambient tower. The argument lifts per-window tensor elements and uses
injectivity for coherence. No interchange of tensor products with
inverse limits or uniform polynomial degree bound is used. -/
noncomputable section
namespace HigherReconstruction.HRForms.RelativeWindowOps33
open scoped TensorProduct Classical
variable {k : Type} [Field k] {A : Ops k} (S : RelativeWindowOps33 A)
variable {U V : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
set_option maxHeartbeats 1150000

private theorem downTensor_include33 (p : ℤ) {i j : ℕ} (h : i≤j)
    (x : (S.tower p).G j ⊗[k] U) :
    ((S.space p i).subtype.rTensor U) (((S.tower p).down i j h).rTensor U x) =
      ((A.D p).down i j h).rTensor U ((S.space p j).subtype.rTensor U x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => rfl

def includeLimit33 (p : ℤ) (U : Type) [AddCommGroup U] [Module k U] :
    (S.tower p).Limit U →ₗ[k] (A.D p).Limit U where
  toFun x := ⟨fun m=>(S.space p m).subtype.rTensor U (x.val m),fun i j h=>by
    rw [←downTensor_include33 S p h,x.property i j h]⟩
  map_add' x y := Subtype.ext (funext fun m=>map_add ((S.space p m).subtype.rTensor U) _ _)
  map_smul' c x := Subtype.ext (funext fun m=>map_smul ((S.space p m).subtype.rTensor U) c _)

theorem includeLimit_injective33 (p : ℤ) (U : Type) [AddCommGroup U] [Module k U] :
    Function.Injective (S.includeLimit33 p U) := by
  intro x y e
  apply Subtype.ext
  funext m
  apply relativeTensorSubtype_injective33 (S.space p m) U
  exact congrArg (fun z : (A.D p).Limit U=>z.val m) e

theorem includeLimit_range33 (p : ℤ) (x : (A.D p).Limit U) :
    x∈LinearMap.range (S.includeLimit33 p U) ↔
      ∀ m, x.val m∈relativeTensorRange33 (U:=U) (S.space p m) := by
  constructor
  · rintro ⟨y,rfl⟩ m
    exact ⟨y.val m,rfl⟩
  intro hx
  choose y hy using hx
  let Y : (S.tower p).Limit U := ⟨y,fun i j h=>by
    apply relativeTensorSubtype_injective33 (S.space p i) U
    rw [downTensor_include33 S p h,hy j,x.property i j h,hy i]⟩
  exact ⟨Y,Subtype.ext (funext hy)⟩

private theorem tensorSubtype_changeForm33 {B : Type} [AddCommGroup B] [Module k B]
    (R : Submodule k B) (F : U →ₗ[k] V) (z : R ⊗[k] U) :
    R.subtype.rTensor V (F.lTensor R z) = F.lTensor B (R.subtype.rTensor U z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => rfl

private theorem includeLimit_at33 (p : ℤ) (U : Type) [AddCommGroup U] [Module k U]
    (x : (S.tower p).Limit U) (m : ℕ) :
    (S.includeLimit33 p U x).val m=(S.space p m).subtype.rTensor U (x.val m) := rfl

theorem includeLimit_changeForm33 (p : ℤ) (F : U →ₗ[k] V) (x : (S.tower p).Limit U) :
    S.includeLimit33 p V (changeForm (S.tower p).G (S.tower p).down F x) =
      changeForm (A.D p).G (A.D p).down F (S.includeLimit33 p U x) := by
  apply Subtype.ext
  funext m
  simp only [includeLimit_at33,changeForm_at]
  exact tensorSubtype_changeForm33 (S.space p m) F (x.val m)

def includeZero33 {n : ℕ} (x : S.ops.Zero n) : A.Zero n :=
  fun a=>S.includeLimit33 (-(a:ℤ)+1) (piece k n a) (x a)

theorem includeZero_injective33 (n : ℕ) : Function.Injective (S.includeZero33 (n:=n)) := by
  intro x y e
  funext a
  exact S.includeLimit_injective33 (-(a:ℤ)+1) (piece k n a) (congrFun e a)

theorem includeZero_range33 {n : ℕ} (x : A.Zero n) :
    (∃ y : S.ops.Zero n,S.includeZero33 y=x) ↔ S.zeroRange x := by
  constructor
  · rintro ⟨y,rfl⟩ a m
    exact ⟨(y a).val m,rfl⟩
  intro hx
  have e (a : ℕ) := (S.includeLimit_range33 (-(a:ℤ)+1) (x a)).mpr (hx a)
  choose y hy using e
  exact ⟨y,funext hy⟩

set_option maxHeartbeats 1600000 in
theorem includeZero_pull33 {n l : ℕ} (θ : Fin (l+1)→Fin (n+1)) (x : S.ops.Zero n) :
    S.includeZero33 (S.ops.restrict θ x) = A.restrict θ (S.includeZero33 x) := by
  unfold includeZero33 Ops.restrict
  funext a
  apply Subtype.ext
  funext m
  simp only [RelativeWindowOps33.ops,includeLimit_at33,changeForm_at]
  simp only [RelativeWindowOps33.tower]
  generalize hz : (x a).val m=z
  clear hz x
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul u v => rfl

#print axioms includeLimit_injective33
#print axioms includeLimit_range33
#print axioms includeLimit_changeForm33
#print axioms includeZero_injective33
#print axioms includeZero_range33
#print axioms includeZero_pull33
end HigherReconstruction.HRForms.RelativeWindowOps33
