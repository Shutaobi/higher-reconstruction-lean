import HigherReconstruction.HRFormsMCModel

/-! Extend a compatible degree-zero array of exact finite maps to the
original tensor curvature. All signs come from the existing HRForms
vertical and binary operations, not from a separate MC equation. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops

open scoped TensorProduct
variable {k : Type} [Field k]

private theorem strictTensorRR31
    {U A B C D : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    (f : A →ₗ[k] B) (g : B →ₗ[k] D) (h : A →ₗ[k] C) (j : C →ₗ[k] D)
    (comm : ∀ a, g (f a) = j (h a)) (x : A ⊗[k] U) :
    g.rTensor U (f.rTensor U x) = j.rTensor U (h.rTensor U x) := by
  induction x with
  | zero => simp
  | add _ _ h₀ h₁ => simp only [map_add,h₀,h₁]
  | tmul a u => simp only [LinearMap.rTensor_tmul,comm]

private theorem strictTensorRL31
    {U V A B : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B]
    (f : A →ₗ[k] B) (g : U →ₗ[k] V) (x : A ⊗[k] U) :
    f.rTensor V (g.lTensor A x) = g.lTensor B (f.rTensor U x) := by
  induction x with
  | zero => simp
  | add _ _ h₀ h₁ => simp only [map_add,h₀,h₁]
  | tmul _ _ => rfl

private theorem strictTensorBinary31
    {A₀ A₁ B₀ B₁ C₀ C₁ : Type}
    [AddCommGroup A₀] [Module k A₀] [AddCommGroup A₁] [Module k A₁]
    [AddCommGroup B₀] [Module k B₀] [AddCommGroup B₁] [Module k B₁]
    [AddCommGroup C₀] [Module k C₀] [AddCommGroup C₁] [Module k C₁]
    (F : A₀ →ₗ[k] B₀ →ₗ[k] C₀) (G : A₁ →ₗ[k] B₁ →ₗ[k] C₁)
    (a : A₀ →ₗ[k] A₁) (b : B₀ →ₗ[k] B₁) (c : C₀ →ₗ[k] C₁)
    (comm : ∀ v w, c (F v w) = G (a v) (b w))
    (n : ℕ) (q e f : ℤ) (x : A₀ ⊗[k] ↥(piece k n e)) (y : B₀ ⊗[k] ↥(piece k n f)) :
    c.rTensor (Forms k n) (binary n q e f F x y) =
      binary n q e f G (a.rTensor ↥(piece k n e) x) (b.rTensor ↥(piece k n f) y) := by
  induction x with
  | zero => simp
  | add _ _ h₀ h₁ => simp only [map_add,LinearMap.add_apply,h₀,h₁]
  | tmul v u =>
    induction y with
    | zero => simp
    | add _ _ h₀ h₁ => simp only [map_add,h₀,h₁]
    | tmul w t => simp only [binary_pure,LinearMap.rTensor_tmul,map_smul,comm]

/-- A checked strict map on the existing finite operations, recorded
degree by degree before extending scalars to polynomial forms. -/
structure FixedRoofStrict31 (A B : Ops k) where
  cut : ∀ p m, (A.D p).G m →ₗ[k] (B.D p).G m
  down : ∀ p {i j} (h : i ≤ j) x,
    (B.D p).down i j h (cut p j x) = cut p i ((A.D p).down i j h x)
  commuteD : ∀ p m x,
    cut (p+1+1) m (A.δ p m x) = B.δ p m (cut (p+1) m x)
  commuteB : ∀ p q m x y,
    cut ((p+1)+(q+1)) m (A.B p q m x y) = B.B p q m (cut (p+1) m x) (cut (q+1) m y)

namespace FixedRoofStrict31
variable {A B : Ops k} (F : FixedRoofStrict31 A B) {n l : ℕ}

def lift31 (p : ℤ) (U : Type) [AddCommGroup U] [Module k U] :
    (A.D p).Limit U →ₗ[k] (B.D p).Limit U where
  toFun x := ⟨fun m => (F.cut p m).rTensor U (x.val m), by
    intro i j h
    exact (strictTensorRR31 (F.cut p j) ((B.D p).down i j h)
      ((A.D p).down i j h) (F.cut p i) (F.down p h) (x.val j)).trans
        (congrArg ((F.cut p i).rTensor U) (x.property i j h))⟩
  map_add' x y := Subtype.ext (funext fun m => map_add ((F.cut p m).rTensor U) (x.val m) (y.val m))
  map_smul' t x := Subtype.ext (funext fun m => map_smul ((F.cut p m).rTensor U) t (x.val m))

theorem lift_at31 (p : ℤ) (U : Type) [AddCommGroup U] [Module k U]
    (x : (A.D p).Limit U) (m : ℕ) :
    (F.lift31 p U x).val m = (F.cut p m).rTensor U (x.val m) := rfl

def onZero31 (x : A.Zero n) : B.Zero n :=
  fun a => F.lift31 (-(a:ℤ)+1) ↥(piece k n a) (x a)

theorem onZero_at31 (x : A.Zero n) (a m : ℕ) :
    ((F.onZero31 x) a).val m = (F.cut (-(a:ℤ)+1) m).rTensor ↥(piece k n a) ((x a).val m) := rfl

/-- Factor the unchanged coefficient/form commutation before introducing
the dependent exterior slot. Both towers use the same form map. -/
private theorem lift_changeForm31 (p : ℤ) {U V : Type}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (g : U →ₗ[k] V) (x : (A.D p).Limit U) :
    F.lift31 p V (changeForm (A.D p).G (A.D p).down g x) =
      changeForm (B.D p).G (B.D p).down g (F.lift31 p U x) := by
  apply Subtype.ext
  funext m
  rw [F.lift_at31, changeForm_at, changeForm_at, F.lift_at31]
  exact strictTensorRL31 (A:=(A.D p).G m) (B:=(B.D p).G m)
    (U:=U) (V:=V) (F.cut p m) g (x.val m)

theorem onZero_pull31 (θ : Fin (l+1) → Fin (n+1)) (x : A.Zero n) :
    F.onZero31 (A.restrict θ x) = B.restrict θ (F.onZero31 x) := by
  funext a
  let p : ℤ := -(a:ℤ)+1
  let U : Type := ↥(piece k n a)
  let V : Type := ↥(piece k l a)
  let g : U →ₗ[k] V := pullPiece k θ a
  change F.lift31 p V (changeForm (A.D p).G (A.D p).down g (x a)) =
    changeForm (B.D p).G (B.D p).down g (F.lift31 p U (x a))
  exact F.lift_changeForm31 p g (x a)

private theorem read_lift31 (x : A.Zero n) (a : ℕ) :
    F.lift31 (-(a:ℤ)+1) (Forms k n) (A.read x a) = B.read (F.onZero31 x) a := by
  let p : ℤ := -(a:ℤ)+1
  let U : Type := ↥(piece k n a)
  let V : Type := Forms k n
  let g : U →ₗ[k] V := (piece k n a).subtype
  change F.lift31 p V (changeForm (A.D p).G (A.D p).down g (x a)) =
    changeForm (B.D p).G (B.D p).down g (F.lift31 p U (x a))
  exact F.lift_changeForm31 p g (x a)

private theorem lift_move31 {p q : ℤ} (e : p = q) (x : A.Gr p n) :
    F.lift31 q (Forms k n) (A.move e x) = B.move e (F.lift31 p (Forms k n) x) := by
  subst q
  rfl

private theorem horizontal_lift31 (x : A.Zero n) (a : ℕ) :
    F.lift31 (-(a:ℤ)+1+1) (Forms k n) (A.horizontal x a) = B.horizontal (F.onZero31 x) a := by
  apply Subtype.ext
  funext m
  have r := congrArg
    (fun t : B.Gr (-(a:ℤ)+1) n => t.val m) (F.read_lift31 x a)
  change (F.cut (-(a:ℤ)+1+1) m).rTensor (Forms k n)
      ((A.δ (-(a:ℤ)) m).rTensor (Forms k n) ((A.read x a).val m)) =
    (B.δ (-(a:ℤ)) m).rTensor (Forms k n) ((B.read (F.onZero31 x) a).val m)
  calc
    _ = (B.δ (-(a:ℤ)) m).rTensor (Forms k n)
          ((F.cut (-(a:ℤ)+1) m).rTensor (Forms k n) ((A.read x a).val m)) :=
      strictTensorRR31 _ _ _ _ (F.commuteD (-(a:ℤ)) m) ((A.read x a).val m)
    _ = _ := congrArg ((B.δ (-(a:ℤ)) m).rTensor (Forms k n)) r

private theorem verticalPart_lift31 (p : ℤ) (x : A.Gr (p+1) n) :
    F.lift31 (p+1) (Forms k n) (A.unary.verticalPart p n x) =
      B.unary.verticalPart p n (F.lift31 (p+1) (Forms k n) x) := by
  apply Subtype.ext
  funext m
  change (F.cut (p+1) m).rTensor (Forms k n)
      (OddRoof.DiscChart.Weight.χ k p •
        (d k n).lTensor ((A.D (p+1)).G m) (x.val m)) =
    OddRoof.DiscChart.Weight.χ k p •
      (d k n).lTensor ((B.D (p+1)).G m) ((F.cut (p+1) m).rTensor (Forms k n) (x.val m))
  rw [map_smul]
  exact congrArg (fun w => OddRoof.DiscChart.Weight.χ k p • w)
    (strictTensorRL31 (F.cut (p+1) m) (d k n) (x.val m))

private theorem vertical_lift31 (x : A.Zero n) (f : ℕ) :
    F.lift31 (-(f:ℤ)+1+1) (Forms k n) (A.vertical x f) = B.vertical (F.onZero31 x) f := by
  cases f with
  | zero => exact map_zero _
  | succ a =>
    unfold vertical
    rw [F.lift_move31, F.verticalPart_lift31, F.read_lift31]

private theorem pairValue_lift31 (p q e f : ℤ)
    (x : (A.D (p+1)).Limit ↥(piece k n e)) (y : (A.D (q+1)).Limit ↥(piece k n f)) :
    F.lift31 ((p+1)+(q+1)) (Forms k n) ((A.pair p q).value q e f x y) =
      (B.pair p q).value q e f
        (F.lift31 (p+1) ↥(piece k n e) x) (F.lift31 (q+1) ↥(piece k n f) y) := by
  apply Subtype.ext
  funext m
  exact strictTensorBinary31 (A.B p q m) (B.B p q m) (F.cut (p+1) m) (F.cut (q+1) m)
    (F.cut ((p+1)+(q+1)) m) (F.commuteB p q m) n q e f (x.val m) (y.val m)

private theorem term_lift31 (x : A.Zero n) (f : ℕ) (i : Fin (f+1)) :
    F.lift31 (-(f:ℤ)+1+1) (Forms k n) (A.term x f i) = B.term (F.onZero31 x) f i := by
  simp only [term,F.lift_move31,F.pairValue_lift31,onZero31]

theorem curvature_lift31 (x : A.Zero n) (f : ℕ) :
    F.lift31 (-(f:ℤ)+1+1) (Forms k n) (A.curv x f) = B.curv (F.onZero31 x) f := by
  simp only [curv,map_add,map_smul,map_sum,F.horizontal_lift31,F.vertical_lift31,F.term_lift31]

theorem onZero_mc31 {x : A.Zero n} (hx : A.MC x) : B.MC (F.onZero31 x) := by
  intro f
  rw [← F.curvature_lift31, hx f, map_zero]

#print axioms lift_at31
#print axioms onZero_at31
#print axioms onZero_pull31
#print axioms curvature_lift31
#print axioms onZero_mc31

end FixedRoofStrict31
end HigherReconstruction.HRForms.Ops
end
