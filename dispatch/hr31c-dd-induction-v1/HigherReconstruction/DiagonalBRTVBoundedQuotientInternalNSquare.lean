import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalSuccAtoms
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private theorem dd_regroup {V : Type*} [AddMonoid V] (a b c d : V)
    (ha : a = 0) (hd : d = 0) (hc : b+c = 0) :
    (a+b)+(c+d) = 0 := by rw [ha, hd, zero_add, add_zero, hc]

private theorem dd_expand {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
    [Module k V] [Module k W] (L : V →ₗ[k] W) (x y : V) (s : k)
    (a b c d : W) (hx : L x = a+b) (hy : L y = c+d) :
    L (x+s • y) = (a+b)+(s • c+s • d) := by
  rw [map_add, map_smul, hx, hy, smul_add]

theorem internalSucc_square_selected (n : ℕ) (D : TailD k K (A:=A) n)
    (hD : ∀ X r, (D X (r+1)).comp (D X r) = 0) (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    internalSucc k K (A:=A) (B:=B) n D (q+1) (internalSucc k K n D q
      (layerIn k K (A:=A) (B:=B) n q i (ULift.up g ⊗ₜ[k] v))) = 0 := by
  let d := regrade (show (q+1-i.2)+1 = (q+1)+1-i.2 by omega) (delta (q+1-i.2) g)
  let g' := regrade (show q+1-i.2 = (q+1)+1-(i.2+1) by omega) g
  have h₀ := internalSucc_read k K (A:=A) (B:=B) n D q i g v
  have h₁ := internalSucc_read k K (A:=A) (B:=B) n D (q+1) i d v
  have h₂ := internalSucc_read k K (A:=A) (B:=B) n D (q+1) (i.1,i.2+1) g'
    (D i.1.val i.2 v)
  refine (congrArg (internalSucc k K (A:=A) (B:=B) n D (q+1)) h₀).trans ?_
  refine (dd_expand k (internalSucc k K (A:=A) (B:=B) n D (q+1)) _ _ _ _ _ _ _ h₁ h₂).trans ?_
  refine dd_regroup _ _ _ _ ?_ ?_ ?_
  · exact internalSucc_diag_outer k K (A:=A) (B:=B) n q i g v
  · exact internalSucc_diag_inner k K (A:=A) (B:=B) n D hD q i g v
  · exact internalSucc_cross_selected k K (A:=A) (B:=B) n q i g (D i.1.val i.2 v)

theorem internalSucc_square (n : ℕ) (D : TailD k K (A:=A) n)
    (hD : ∀ X r, (D X (r+1)).comp (D X r) = 0) (q : ℤ) :
    (internalSucc k K (A:=A) (B:=B) n D (q+1)).comp (internalSucc k K n D q) = 0 := by
  classical
  apply DirectSum.linearMap_ext (R:=k)
    (M:=fun i : OneIdx K => (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) ⊗[k]
      (block k K A n i.1.val i.2 : Type (u+1)))
  intro i
  apply TensorProduct.ext'
  intro x v
  cases x with
  | up g =>
    change internalSucc k K (A:=A) (B:=B) n D (q+1) (internalSucc k K n D q
      (layerIn k K (A:=A) (B:=B) n q i (ULift.up g ⊗ₜ[k] v))) = 0
    exact internalSucc_square_selected k K (A:=A) (B:=B) n D hD q i g v

def internalN (A : BoundedCoh R) (n : ℕ) : TailD k K (A:=A) n :=
  Nat.rec (motive := fun m => TailD k K (A:=A) m)
    (fun X r => dZeroBlock k K (A:=A) (B:=X) r)
    (fun m D X r => internalSucc k K (A:=A) (B:=X) m D r) n

theorem internalN_zero (q : ℤ) :
    internalN k K A 0 B q = dZeroBlock k K (A:=A) (B:=B) q := rfl

theorem internalN_square (A : BoundedCoh R) (n : ℕ) :
    ∀ (X : BoundedCoh R) (q : ℤ),
      (internalN k K A n X (q+1)).comp (internalN k K A n X q) = 0 := by
  induction n with
  | zero =>
    intro X q
    apply LinearMap.ext
    intro x
    change dZeroBlock k K (A:=A) (B:=X) (q+1) (dZeroBlock k K q x) = 0
    exact congrArg ULift.up (delta_square q x.down)
  | succ n ih =>
    intro X q
    exact internalSucc_square k K (A:=A) (B:=X) n (internalN k K A n) ih q

#print axioms internalSucc_square_selected
#print axioms internalSucc_square
#print axioms internalN_square
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
