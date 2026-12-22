import HigherReconstruction.DiagonalKellerLiteralMixedGraphWalkFaces21
import HigherReconstruction.DiagonalWalkNativeHochTensor31

/-! Independent middle unary face of the two-sided bar. The middle
factor is the *unsuspended* original P_F. In A ⊗ P_F ⊗ B its dg
tensor differential contribution is (−1)^|A| times d_P, and
the Hom differential contributes −(−1)^q times precomposition.
The native comparison below checks only this one face. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

def nativeKellerMixedMiddleSlotD21 {a : S} {b : T} (prefix p : ℤ) :
    (M.hom b (F.obj a)).X p →ₗ[k] (M.hom b (F.obj a)).X (p+1) :=
  if prefix%2=0 then (M.hom b (F.obj a)).d p else -((M.hom b (F.obj a)).d p)

theorem nativeKellerMixedMiddleSlotD_apply21 {a : S} {b : T} (prefix p : ℤ)
    (z : (M.hom b (F.obj a)).X p) :
    nativeKellerMixedMiddleSlotD21 F prefix p z = twist prefix ((M.hom b (F.obj a)).d p z) := by
  unfold nativeKellerMixedMiddleSlotD21 twist
  split <;> rfl

def nativeKellerMixedMiddleTensorD21 {a a₁ : S} {b₀ b : T}
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b) (p : ℤ) :
    (nativeHochTensor31 L v ⊗[k] ((M.hom b (F.obj a)).X p ⊗[k] nativeHochTensor31 M u)) →ₗ[k]
    (nativeHochTensor31 L v ⊗[k] ((M.hom b (F.obj a)).X (p+1) ⊗[k] nativeHochTensor31 M u)) :=
  TensorProduct.map LinearMap.id
    (TensorProduct.map (nativeKellerMixedMiddleSlotD21 F (nativeHochDeg31 v) p) LinearMap.id)

theorem nativeKellerMixedMiddleTensorD_pure21 {a a₁ : S} {b₀ b : T} {p : ℤ}
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTensor31 L v) (z : (M.hom b (F.obj a)).X p) (y : nativeHochTensor31 M u) :
    nativeKellerMixedMiddleTensorD21 F v u p (x ⊗ₜ[k] (z ⊗ₜ[k] y)) =
      x ⊗ₜ[k] (twist (nativeHochDeg31 v) ((M.hom b (F.obj a)).d p z) ⊗ₜ[k] y) := by
  simp only [nativeKellerMixedMiddleTensorD21,TensorProduct.map_tmul,LinearMap.id_apply,
    nativeKellerMixedMiddleSlotD_apply21]

def nativeKellerMixedMiddleHomTerm21 {a : S} {b : T} {V : Type h} [AddCommGroup V] [Module k V]
    (prefix q p : ℤ) (c : (M.hom b (F.obj a)).X (p+1) →ₗ[k] V) (z : (M.hom b (F.obj a)).X p) : V :=
  -twist q (c (nativeKellerMixedMiddleSlotD21 F prefix p z))

theorem literalMixedGraphKellerMiddleUnary21 {a a₁ : S} {b₀ b : T} {p q n : ℤ}
    (f : TermsAt (glue F) (q+1)) (v : Walk L a a₁)
    (z : (M.hom b (F.obj a)).X p) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(u.map (right F)).deg)+(q+1)+1=n)
    (c : (M.hom b (F.obj a)).X (p+1) →ₗ[k] (M.hom b₀ (F.obj a₁)).X n)
    (read : ∀ z' : (M.hom b (F.obj a)).X (p+1),
      c z' = twist v.deg (f (literalMixedGraphWalk21 F v z' u) (n:=n)
        (by rw [literalMixedGraphWalk_degree21]; rw [deg_map,deg_map] at h; omega))) :
    twist v.deg (-inside f (v.map (left F)) z (u.map (right F)) h) =
      nativeKellerMixedMiddleHomTerm21 F v.deg q p c z := by
  let Z : (M.hom b₀ (F.obj a₁)).X n :=
    f (literalMixedGraphWalk21 F v ((M.hom b (F.obj a)).d p z) u) (n:=n)
      (by rw [literalMixedGraphWalk_degree21]; rw [deg_map,deg_map] at h; omega)
  have hInside : inside f (v.map (left F)) z (u.map (right F)) h = -twist (v.deg+(q+1)) Z :=
    literalMixedGraphWalk_inside21 F f v z u h
  have hRead : c ((M.hom b (F.obj a)).d p z) = twist v.deg Z := read _
  rw [hInside,neg_neg,nativeKellerMixedMiddleHomTerm21,nativeKellerMixedMiddleSlotD_apply21,
    twist_map c,hRead]
  calc
    _ = twist (v.deg+(v.deg+(q+1))) Z := (DiagonalRight.twist_sum _ _ _).symm
    _ = -twist (q+(v.deg+v.deg)) Z := by
      rw [show v.deg+(v.deg+(q+1))=(q+(v.deg+v.deg))+1 by omega,twist_succ]
    _ = _ := congrArg Neg.neg ((DiagonalRight.twist_sum q (v.deg+v.deg) Z).trans
      (congrArg (twist q) (DiagonalRight.twist_sum v.deg v.deg Z)))

#print axioms nativeKellerMixedMiddleSlotD_apply21
#print axioms nativeKellerMixedMiddleTensorD_pure21
#print axioms literalMixedGraphKellerMiddleUnary21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
