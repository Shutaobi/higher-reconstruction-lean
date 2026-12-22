import HigherReconstruction.DiagonalBRTVNativeSizedRightFamily31

/-! Same frozen proofs, now without a small object universe.


# The actual cochain complex of maps between right dg modules
-/

namespace HigherReconstruction.DiagonalNativeSizedRight31
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,v} Λ}
    {M N P : ModuleR Q}

theorem graded_ext {n : ℤ} {f g : graded M N n}
    (h : ∀ X q t (e : n+q=t) x, f.val X q t ⟨e⟩ x = g.val X q t ⟨e⟩ x) :
    f = g := by
  apply Subtype.ext
  funext X q t e
  exact LinearMap.ext (h X q t e.down)

def boundary (M N : ModuleR Q) (n : ℤ) : graded M N n →ₗ[Λ] graded M N (n+1) where
  toFun f := ⟨delta f.val,delta_linear _ f.property⟩
  map_add' f g := by
    apply graded_ext
    intro X q t e x
    obtain ⟨rfl⟩ : n+q+1=t := by omega
    change delta (f.val + g.val) X q (n+q+1) ⟨e⟩ x =
      delta f.val X q (n+q+1) ⟨e⟩ x + delta g.val X q (n+q+1) ⟨e⟩ x
    rw [delta_apply _ X rfl,delta_apply _ X rfl,delta_apply _ X rfl]
    simp only [Pi.add_apply,LinearMap.add_apply,map_add]
    unfold twist
    split <;> abel
  map_smul' c f := by
    apply graded_ext
    intro X q t e x
    obtain ⟨rfl⟩ : n+q+1=t := by omega
    change delta (c • f.val) X q (n+q+1) ⟨e⟩ x = c • delta f.val X q (n+q+1) ⟨e⟩ x
    rw [delta_apply _ X rfl,delta_apply _ X rfl]
    simp only [Pi.smul_apply,LinearMap.smul_apply,map_smul,smul_sub]
    unfold twist
    split <;> first | rfl | rw [smul_neg]

theorem delta_sq {n : ℤ} (f : Family M N n) (X : Q.Obj) (q : ℤ) (x : (M.c X).X q) :
    delta (delta f) X q (n+q+1+1) ⟨by omega⟩ x = 0 := by
  rw [delta_apply _ X (shifted (rfl : n+q=n+q)),delta_apply _ X rfl,
    delta_apply _ X (show n+(q+1)=n+q+1 by omega),map_sub,twist_map,(N.c X).dd,
    (M.c X).dd,map_zero,twist_succ]
  unfold twist
  split <;> abel

def maps (M N : ModuleR Q) : Cochain.{u,v} Λ where
  X n := graded M N n
  d := boundary M N
  dd n f := by
    apply graded_ext
    intro X q t e x
    obtain ⟨rfl⟩ : n+q+1+1=t := by omega
    exact delta_sq f.val X q x

theorem maps_d {n : ℤ} (f : (maps M N).X n) (X : Q.Obj)
    {q t : ℤ} (e : n+q=t) (x : (M.c X).X q) :
    ((maps M N).d n f).val X q (t+1) ⟨shifted e⟩ x =
      (N.c X).d t (f.val X q t ⟨e⟩ x) -
      twist n (f.val X (q+1) (t+1) ⟨by omega⟩ ((M.c X).d q x)) :=
  delta_apply f.val X e x

#print axioms boundary
#print axioms delta_sq
#print axioms maps
end
end HigherReconstruction.DiagonalNativeSizedRight31
