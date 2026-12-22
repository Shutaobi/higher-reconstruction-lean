import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawWordCarrierRead31

/-! The literal graded action of a source arrow on a raw block: it changes
only the first Hom and acts by the actual source dg multiplication there. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}

def jetRawPureHead31 (n : ℕ) (A B : X) (q : ℤ) (i : literalRawStepIdx31 Acy)
    (y : (literalRawBlock31 L Acy n A i.1.val i.2).V) :
    (L.hom i.1.val B).X (q+1-i.2) →ₗ[k] (literalRawBlock31 L Acy (n+1) A B q).V :=
  (DirectSum.lof k (literalRawStepIdx31 Acy) (literalRawBlockCell31 L Acy n A B q) i).comp
    ((TensorProduct.mk k _ _).flip y)

theorem jetRawPureHead_read31 (n : ℕ) (A B : X) (q : ℤ) (i : literalRawStepIdx31 Acy)
    (x : (L.hom i.1.val B).X (q+1-i.2)) (y : (literalRawBlock31 L Acy n A i.1.val i.2).V) :
    jetRawPureHead31 n A B q i y x = literalRawBlockPureIn31 n A B q i x y := rfl

def jetRawHeadCell31 {B C : X} {p q m : ℤ} (e : p+q=m) (n : ℕ) (A : X)
    (i : literalRawStepIdx31 Acy) (f : (L.hom B C).X p) :
    literalRawBlockCell31 L Acy n A B q i →ₗ[k] literalRawBlockCell31 L Acy n A C m i :=
  TensorProduct.map (L.m (show p+(q+1-i.2)=m+1-i.2 by omega) f) LinearMap.id

def jetRawHeadBlock31 {B C : X} {p q m : ℤ} (e : p+q=m) (A : X) (f : (L.hom B C).X p) :
    (n : ℕ) → (literalRawBlock31 L Acy n A B q).V →ₗ[k] (literalRawBlock31 L Acy n A C m).V
  | 0 => L.m e f
  | n+1 => DirectSum.toModule k (literalRawStepIdx31 Acy) _
      (fun i => (DirectSum.lof k (literalRawStepIdx31 Acy) (literalRawBlockCell31 L Acy n A C m) i).comp
        (jetRawHeadCell31 e n A i f))

private theorem jetRaw_toModule_lof31 {J W : Type (u+1)} [AddCommGroup W] [Module k W]
    {V : J → Type (u+1)} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (d₁ d₂ : DecidableEq J) (f : ∀ i, V i →ₗ[k] W) (i : J) (x : V i) :
    (letI : DecidableEq J := d₁; DirectSum.toModule k J W f)
      ((letI : DecidableEq J := d₂; DirectSum.lof k J V i) x) = f i x := by
  have e : d₂ = d₁ := by
    funext a b
    exact Subsingleton.elim _ _
  subst d₂
  letI : DecidableEq J := d₁
  simp only [DirectSum.toModule_lof]

theorem jetRawHeadBlock_pure31 {B C : X} {p q m : ℤ} (e : p+q=m)
    (n : ℕ) (A : X) (i : literalRawStepIdx31 Acy) (f : (L.hom B C).X p)
    (x : (L.hom i.1.val B).X (q+1-i.2)) (y : (literalRawBlock31 L Acy n A i.1.val i.2).V) :
    jetRawHeadBlock31 e A f (n+1) (literalRawBlockPureIn31 n A B q i x y) =
      literalRawBlockPureIn31 n A C m i (L.m (show p+(q+1-i.2)=m+1-i.2 by omega) f x) y := by
  let row (j : literalRawStepIdx31 Acy) :
      literalRawBlockCell31 L Acy n A B q j →ₗ[k] (literalRawBlock31 L Acy (n+1) A C m).V :=
    (DirectSum.lof k (literalRawStepIdx31 Acy) (literalRawBlockCell31 L Acy n A C m) j).comp
      (jetRawHeadCell31 e n A j f)
  have hr : jetRawHeadBlock31 e A f (n+1) (literalRawBlockPureIn31 n A B q i x y) =
      row i (x ⊗ₜ[k] y) := by
    rw [literalRawBlockPureIn31,jetRawHeadBlock31]
    exact jetRaw_toModule_lof31 _ _ row i _
  refine hr.trans ?_
  let j := DirectSum.lof k (literalRawStepIdx31 Acy) (literalRawBlockCell31 L Acy n A C m) i
  let g : (L.hom i.1.val B).X (q+1-i.2) →ₗ[k] (L.hom i.1.val C).X (m+1-i.2) :=
    L.m (a:=i.1.val) (show p+(q+1-i.2)=m+1-i.2 by omega) f
  let z : (literalRawBlock31 L Acy n A i.1.val i.2).V →ₗ[k]
      (literalRawBlock31 L Acy n A i.1.val i.2).V := LinearMap.id
  change j (TensorProduct.map g z (x ⊗ₜ[k] y)) = j (g x ⊗ₜ[k] y)
  exact congrArg j (TensorProduct.map_tmul g z x y)

#print axioms jetRawPureHead31
#print axioms jetRawPureHead_read31
#print axioms jetRawHeadCell31
#print axioms jetRawHeadBlock31
#print axioms jetRawHeadBlock_pure31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
