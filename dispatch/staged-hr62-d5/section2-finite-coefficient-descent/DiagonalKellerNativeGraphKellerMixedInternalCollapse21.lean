import HigherReconstruction.DiagonalKellerNativeHochBarInternalMerge21
import HigherReconstruction.DiagonalKellerLiteralMixedGraphPureLeftMerge21
import HigherReconstruction.DiagonalKellerLiteralMixedGraphPureRightMerge21

/-! Compare the two original native internal-collapse summands with
the corresponding independently signed side-slot multiplications.
The coefficient reads the actual same Walk with just the selected
pair replaced. Its suspension-past-A phase is attached to that new
Walk, not reused from the old input. No whole differential is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

private theorem nativeKellerBarInternalCollapse_phase21 {V : Type h} [AddCommGroup V]
    (d a q b e : ℤ) (hs : d+a=q+(b+e)) (Z : V) :
    twist d (-twist a Z) = -twist q (twist b (twist e Z)) := by
  have hn : twist d (-twist a Z) = -twist d (twist a Z) := by
    unfold twist
    by_cases hd : d%2=0
    · simp only [if_pos hd]
    · simp only [if_neg hd]
  calc
    _ = -twist d (twist a Z) := hn
    _ = -twist (d+a) Z := congrArg Neg.neg (DiagonalRight.twist_sum d a Z).symm
    _ = -twist (q+(b+e)) Z := congrArg (fun n : ℤ => -twist n Z) hs
    _ = _ := congrArg Neg.neg ((DiagonalRight.twist_sum q (b+e) Z).trans
      (congrArg (twist q) (DiagonalRight.twist_sum b e Z)))

theorem literalMixedGraphKellerPrefixInternalCollapse21 {c a₀ a₁ a₂ a₃ : S} {b₀ b : T} {p j m q n : ℤ}
    (f : TermsAt (glue F) (q+1)) (v : Walk L a₂ a₃)
    (x : (L.hom a₁ a₂).X p) (y : (L.hom a₀ a₁).X j)
    (w : Walk L c a₀) (z : (M.hom b (F.obj c)).X m) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(j-1+(literalMixedGraphWalk21 F w z u).deg))+(q+1)+1=n)
    (C : (L.hom a₀ a₂).X (p+j) →ₗ[k] (M.hom b₀ (F.obj a₃)).X n)
    (read : ∀ xy : (L.hom a₀ a₂).X (p+j),
      C xy = twist (v.deg+(p+j-1+w.deg))
        (f (literalMixedGraphWalk21 F (v.append (Walk.cons xy w)) z u) (n:=n)
          (by rw [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
              rw [Walk.deg_map,literalMixedGraphWalk_degree21] at h; omega))) :
    twist (v.append (Walk.cons x (Walk.cons y w))).deg
      (-collapse f (v.map (left F)) ((left F).push a₁ a₂ p x) ((left F).push a₀ a₁ j y)
        (literalMixedGraphWalk21 F w z u) h) =
      -twist q (C (nativeKellerBarSlotMerge21 L v.deg p j (x ⊗ₜ[k] y))) := by
  let xy : (L.hom a₀ a₂).X (p+j) := L.m (rfl : p+j=p+j) x y
  let Z : (M.hom b₀ (F.obj a₃)).X n :=
    f (literalMixedGraphWalk21 F (v.append (Walk.cons xy w)) z u) (n:=n)
      (by rw [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
          rw [Walk.deg_map,literalMixedGraphWalk_degree21] at h; omega)
  have hc : collapse f (v.map (left F)) ((left F).push a₁ a₂ p x) ((left F).push a₀ a₁ j y)
      (literalMixedGraphWalk21 F w z u) h = twist (v.deg+(q+1)+(p-1)) Z :=
    literalMixedGraphWalk_collapsePureLeft21 F f v x y w z u h
  have hr : C xy = twist (v.deg+(p+j-1+w.deg)) Z := read xy
  rw [Walk.deg_append,Walk.deg_cons,Walk.deg_cons]
  calc
    _ = twist (v.deg+(p-1+(j-1+w.deg))) (-twist (v.deg+(q+1)+(p-1)) Z) :=
      congrArg (fun X : (M.hom b₀ (F.obj a₃)).X n => twist (v.deg+(p-1+(j-1+w.deg))) (-X)) hc
    _ = _ := by
      have hs : C (twist (v.deg+(p-1)) (L.m (rfl : p+j=p+j) x y)) =
          twist (v.deg+(p-1)) (twist (v.deg+(p+j-1+w.deg)) Z) :=
        (twist_map C (v.deg+(p-1)) xy).trans (congrArg (twist (v.deg+(p-1))) hr)
      rw [nativeKellerBarSlotMerge_tmul21,hs]
      exact nativeKellerBarInternalCollapse_phase21 _ _ _ _ _ (by omega) Z

theorem literalMixedGraphKellerSuffixInternalCollapse21 {a a₁ : S} {b b₀ b₁ b₂ b₃ : T} {p j m q n : ℤ}
    (f : TermsAt (glue F) (q+1)) (v : Walk L a a₁)
    (z : (M.hom b₃ (F.obj a)).X m) (w : Walk M b₂ b₃)
    (x : (M.hom b₁ b₂).X p) (y : (M.hom b₀ b₁).X j) (u : Walk M b b₀)
    (h : (literalMixedGraphWalk21 F v z w).deg+(p-1+(j-1+(u.map (right F)).deg))+(q+1)+1=n)
    (C : (M.hom b₀ b₂).X (p+j) →ₗ[k] (M.hom b (F.obj a₁)).X n)
    (read : ∀ xy : (M.hom b₀ b₂).X (p+j),
      C xy = twist v.deg
        (f (literalMixedGraphWalk21 F v z (w.append (Walk.cons xy u))) (n:=n)
          (by rw [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
              rw [literalMixedGraphWalk_degree21,Walk.deg_map] at h; omega))) :
    twist v.deg (-collapse f (literalMixedGraphWalk21 F v z w)
      ((right F).push b₁ b₂ p x) ((right F).push b₀ b₁ j y) (u.map (right F)) h) =
      -twist q (C (nativeKellerBarSlotMerge21 M (v.deg+m+w.deg) p j (x ⊗ₜ[k] y))) := by
  let xy : (M.hom b₀ b₂).X (p+j) := M.m (rfl : p+j=p+j) x y
  let Z : (M.hom b (F.obj a₁)).X n :=
    f (literalMixedGraphWalk21 F v z (w.append (Walk.cons xy u))) (n:=n)
      (by rw [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
          rw [literalMixedGraphWalk_degree21,Walk.deg_map] at h; omega)
  have hc : collapse f (literalMixedGraphWalk21 F v z w)
      ((right F).push b₁ b₂ p x) ((right F).push b₀ b₁ j y) (u.map (right F)) h =
      twist ((v.deg+(m-1+w.deg))+(q+1)+(p-1)) Z :=
    literalMixedGraphWalk_collapsePureRight21 F f v z w x y u h
  have hr : C xy = twist v.deg Z := read xy
  calc
    _ = twist v.deg (-twist ((v.deg+(m-1+w.deg))+(q+1)+(p-1)) Z) :=
      congrArg (fun X : (M.hom b (F.obj a₁)).X n => twist v.deg (-X)) hc
    _ = _ := by
      have hs : C (twist (v.deg+m+w.deg+(p-1)) (M.m (rfl : p+j=p+j) x y)) =
          twist (v.deg+m+w.deg+(p-1)) (twist v.deg Z) :=
        (twist_map C (v.deg+m+w.deg+(p-1)) xy).trans (congrArg (twist (v.deg+m+w.deg+(p-1))) hr)
      rw [nativeKellerBarSlotMerge_tmul21,hs]
      exact nativeKellerBarInternalCollapse_phase21 _ _ _ _ _ (by omega) Z

#print axioms literalMixedGraphKellerPrefixInternalCollapse21
#print axioms literalMixedGraphKellerSuffixInternalCollapse21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
