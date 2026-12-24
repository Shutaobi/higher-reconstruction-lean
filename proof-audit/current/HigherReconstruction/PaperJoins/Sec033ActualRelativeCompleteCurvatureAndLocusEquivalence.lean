import HigherReconstruction.PaperJoins.Sec033ActualRelativeCompleteTensorLimitInclusion

/-! Curvature under the concrete relative tensor inclusion is precisely
the original curvature. Therefore the range description is equivalent
to the genuine all-dimensional MC locus of the restricted operations;
it is not an enlarged simplicial set with a different equation. -/
noncomputable section
namespace HigherReconstruction.HRForms.RelativeWindowOps33
open scoped TensorProduct Classical
open HigherReconstruction.OddRoof.DiscChart.Weight (χ)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial
section GenericBinary
set_option maxHeartbeats 1350000
variable {k : Type} [Field k]
variable {A B C A' B' C' : Type}
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [AddCommGroup A'] [Module k A']
  [AddCommGroup B'] [Module k B'] [AddCommGroup C'] [Module k C']

private theorem finiteBinarySection33 (n : ℕ) (q e f : ℤ)
    (R₁ : A →ₗ[k] A') (R₂ : B →ₗ[k] B') (R₃ : C →ₗ[k] C')
    (F : A →ₗ[k] B →ₗ[k] C) (F' : A' →ₗ[k] B' →ₗ[k] C')
    (compat : ∀ a b, R₃ (F a b) = F' (R₁ a) (R₂ b))
    (x : A ⊗[k] ↥(piece k n e)) (y : B ⊗[k] ↥(piece k n f)) :
    R₃.rTensor (Forms k n) (HRForms.binary n q e f F x y) =
      HRForms.binary n q e f F' (R₁.rTensor (piece k n e) x)
        (R₂.rTensor (piece k n f) y) := by
  induction x with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | tmul v a =>
    induction y with
    | zero => simp
    | add c d hc hd => simp only [map_add,hc,hd]
    | tmul w b =>
      rw [HRForms.binary_pure,map_smul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul,HRForms.binary_pure,compat]
end GenericBinary

variable {k : Type} [Field k] {A : Ops k} (S : RelativeWindowOps33 A)
set_option maxHeartbeats 1350000
set_option maxRecDepth 3200

private theorem includeLimitAtCurv33 (p : ℤ) (U : Type) [AddCommGroup U] [Module k U]
    (x : (S.tower p).Limit U) (m : ℕ) :
    (S.includeLimit33 p U x).val m = (S.space p m).subtype.rTensor U (x.val m) := rfl

private theorem includeRead33 {n : ℕ} (x : S.ops.Zero n) (a : ℕ) :
    S.includeLimit33 (-(a:ℤ)+1) (Forms k n) (S.ops.read x a) =
      A.read (S.includeZero33 x) a := by
  unfold Ops.read includeZero33
  apply Subtype.ext
  funext m
  simp only [RelativeWindowOps33.ops,includeLimitAtCurv33,changeForm_at]
  simp only [RelativeWindowOps33.tower]
  generalize hz : (x a).val m=z
  clear hz x
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul u v => rfl

private theorem includeMove33 {n : ℕ} {p q : ℤ} (e : p=q) (x : S.ops.Gr p n) :
    S.includeLimit33 q (Forms k n) (S.ops.move e x) =
      A.move e (S.includeLimit33 p (Forms k n) x) := by
  subst q
  rfl

private theorem includeHorizontal33 (p : ℤ) (U : Type) [AddCommGroup U] [Module k U]
    (x : (S.tower (p+1)).Limit U) :
    S.includeLimit33 (p+1+1) U (S.ops.unary.horizontal p U x) =
      A.unary.horizontal p U (S.includeLimit33 (p+1) U x) := by
  apply Subtype.ext
  funext m
  change (S.space (p+1+1) m).subtype.rTensor U ((S.diff p m).rTensor U (x.val m)) =
    (A.δ p m).rTensor U ((S.space (p+1) m).subtype.rTensor U (x.val m))
  generalize x.val m=z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => rfl

private theorem includeVerticalPart33 (p : ℤ) (n : ℕ)
    (x : (S.tower (p+1)).Limit (Forms k n)) :
    S.includeLimit33 (p+1) (Forms k n) (S.ops.unary.verticalPart p n x) =
      A.unary.verticalPart p n (S.includeLimit33 (p+1) (Forms k n) x) := by
  change S.includeLimit33 (p+1) (Forms k n)
    ((χ k p) • changeForm (S.tower (p+1)).G (S.tower (p+1)).down (d k n) x) =
      (χ k p) • changeForm (A.D (p+1)).G (A.D (p+1)).down (d k n)
        (S.includeLimit33 (p+1) (Forms k n) x)
  rw [map_smul,S.includeLimit_changeForm33]

private theorem includePairValue33 {n : ℕ} (p q t e f : ℤ)
    (x : (S.tower (p+1)).Limit (piece k n e))
    (y : (S.tower (q+1)).Limit (piece k n f)) :
    S.includeLimit33 ((p+1)+(q+1)) (Forms k n) ((S.ops.pair p q).value t e f x y) =
      (A.pair p q).value t e f
        (S.includeLimit33 (p+1) (piece k n e) x) (S.includeLimit33 (q+1) (piece k n f) y) := by
  apply Subtype.ext
  funext m
  change (S.space ((p+1)+(q+1)) m).subtype.rTensor (Forms k n)
      (HRForms.binary n t e f (S.binary p q m) (x.val m) (y.val m)) =
    HRForms.binary n t e f (A.B p q m)
      ((S.space (p+1) m).subtype.rTensor (piece k n e) (x.val m))
      ((S.space (q+1) m).subtype.rTensor (piece k n f) (y.val m))
  exact finiteBinarySection33 n t e f
    (S.space (p+1) m).subtype (S.space (q+1) m).subtype
    (S.space ((p+1)+(q+1)) m).subtype (S.binary p q m) (A.B p q m)
    (fun _ _ => rfl) (x.val m) (y.val m)

theorem includeCurvature33 {n : ℕ} (x : S.ops.Zero n) (f : ℕ) :
    S.includeLimit33 (-(f:ℤ)+1+1) (Forms k n) (S.ops.curv x f) =
      A.curv (S.includeZero33 x) f := by
  have hh : S.includeLimit33 (-(f:ℤ)+1+1) (Forms k n) (S.ops.horizontal x f) =
      A.horizontal (S.includeZero33 x) f := by
    rw [Ops.horizontal,Ops.horizontal,S.includeHorizontal33,S.includeRead33]
  have hv : S.includeLimit33 (-(f:ℤ)+1+1) (Forms k n) (S.ops.vertical x f) =
      A.vertical (S.includeZero33 x) f := by
    cases f
    · rw [Ops.vertical,Ops.vertical,map_zero]
    · rw [Ops.vertical,Ops.vertical,S.includeMove33,S.includeVerticalPart33,S.includeRead33]
  have ht (i : Fin (f+1)) :
      S.includeLimit33 (-(f:ℤ)+1+1) (Forms k n) (S.ops.term x f i) =
        A.term (S.includeZero33 x) f i := by
    rw [Ops.term,Ops.term,S.includeMove33,S.includePairValue33]
    rfl
  simp only [Ops.curv,map_add,map_smul,map_sum,hh,hv,ht]

theorem includeMC_iff33 {n : ℕ} (x : S.ops.Zero n) :
    S.ops.MC x ↔ A.MC (S.includeZero33 x) := by
  constructor
  · intro h f
    rw [←S.includeCurvature33,h f,map_zero]
  · intro h f
    apply S.includeLimit_injective33 (-(f:ℤ)+1+1) (Forms k n)
    rw [S.includeCurvature33,h f,map_zero]

def includeMCLocus33 : Map (locus S.ops) S.imageLocus33 where
  app _ x := ⟨⟨S.includeZero33 x.val,(S.includeMC_iff33 x.val).mp x.property⟩,
    (S.includeZero_range33 _).mp ⟨x.val,rfl⟩⟩
  natural θ x := Subtype.ext (Subtype.ext (S.includeZero_pull33 θ x.val).symm)

theorem includeMCLocus_bijective33 (n : ℕ) :
    Function.Bijective (S.includeMCLocus33.app n) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply S.includeZero_injective33 n
    exact congrArg (fun z : S.imageLocus33.obj n=>z.val.val) h
  · intro x
    obtain ⟨z,hz⟩ := (S.includeZero_range33 x.val.val).mpr x.property
    have h : S.ops.MC z := (S.includeMC_iff33 z).mpr (hz.symm ▸ x.val.property)
    exact ⟨⟨z,h⟩,Subtype.ext (Subtype.ext hz)⟩

#print axioms includeCurvature33
#print axioms includeMC_iff33
#print axioms includeMCLocus33
#print axioms includeMCLocus_bijective33
end HigherReconstruction.HRForms.RelativeWindowOps33
