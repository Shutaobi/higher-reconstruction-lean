import HigherReconstruction.DiagonalWalkRecursion
import HigherReconstruction.DiagonalGraphTable

/-! The B-block contribution to the original graph differential.
If the cochain vanishes on words ending in A, all scanned faces
(including the final one) vanish on those same endpoints. Only the
literal first outer face can cross from the B-block to the mixed block. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk DiagonalWeights

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

def LiteralGraphEndsLeftZero21 {r : ℤ} (f : TermsAt (glue F) r) : Prop :=
  ∀ {x : S ⊕ T} {a : S} {n : ℤ} (v : Walk (glue F) x (.inl a))
    (h : v.deg+r=n), f v h=0

private theorem literalGraphEndsLeftZero_following21 {x y d : S ⊕ T} {a : S} {p r n : ℤ}
    (f : TermsAt (glue F) r) (hf : LiteralGraphEndsLeftZero21 F f)
    (v : Walk (glue F) y (.inl a)) (z : ((glue F).hom d y).X p)
    (q : Walk (glue F) x d) (h : v.deg+(p-1+q.deg)+r+1=n) :
    following f v z q h = 0 := by
  cases q with
  | nil =>
    rw [following_nil]
    unfold finalFace
    have hz : f (n:=v.deg+r) v rfl = 0 := hf v rfl
    have e : (v.deg+r)+p=n := by
      rw [deg_nil] at h
      omega
    let back (c : ((glue F).hom y (.inl a)).X (v.deg+r)) : ((glue F).hom x (.inl a)).X n :=
      -twist (v.deg+r) ((glue F).m (a:=x) (b:=y) (c:=.inl a) e c z)
    change back (f (n:=v.deg+r) v rfl) = 0
    exact (congrArg back hz).trans (by
      dsimp only [back]
      rw [map_zero,LinearMap.zero_apply,DiagonalEnriched.twist_zero,neg_zero])
  | cons z' q =>
    rw [following_cons]
    unfold collapse Table.Walk.Slot
    exact (congrArg (twist (v.deg+r+(p-1))) (hf (n:=n) _ _)).trans
      (DiagonalEnriched.twist_zero _)

theorem literalGraphEndsLeftZero_scan21 {x y : S ⊕ T} {a : S} {r n : ℤ}
    (f : TermsAt (glue F) r) (hf : LiteralGraphEndsLeftZero21 F f) (q : Walk (glue F) x y) :
    ∀ (v : Walk (glue F) y (.inl a)) (h : v.deg+q.deg+r+1=n), scan f v q h = 0 := by
  induction q with
  | nil =>
    intro v h
    exact scan_nil f v h
  | cons z q ih =>
    intro v h
    have hi : inside f v z q h = 0 := by
      unfold inside Table.Walk.Slot
      calc
        _ = -twist (v.deg+r) (0 : ((glue F).hom x (.inl a)).X n) :=
          congrArg (fun c : ((glue F).hom x (.inl a)).X n => -twist (v.deg+r) c) (hf (n:=n) _ _)
        _ = 0 := by rw [DiagonalEnriched.twist_zero,neg_zero]
    simp only [scan_cons,hi,literalGraphEndsLeftZero_following21 F f hf,ih,zero_add]

theorem literalGraphEndsLeftZero_rhs21 {x : S ⊕ T} {a : S} {r n : ℤ}
    (f : TermsAt (glue F) r) (hf : LiteralGraphEndsLeftZero21 F f)
    (w : Walk (glue F) x (.inl a)) (h : w.deg+r+1=n) :
    rhs f w h = front f w h := by
  unfold rhs
  rw [literalGraphEndsLeftZero_scan21 F f hf,add_zero]

#print axioms LiteralGraphEndsLeftZero21
#print axioms literalGraphEndsLeftZero_scan21
#print axioms literalGraphEndsLeftZero_rhs21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
