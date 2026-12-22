import HigherReconstruction.DiagonalWalkRecursion
import HigherReconstruction.DiagonalGraphTable

/-! The original front and last outer faces of a cochain supported on
right-to-left endpoints cannot contribute at any other endpoints.
If the shorter word is mixed, composing in the missing direction
uses the literal zero entry of the original triangular multiplication. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk DiagonalWeights

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

def graphNonMixedEndpoints21 : (S ⊕ T) → (S ⊕ T) → Prop
  | .inr _,.inl _ => False
  | _,_ => True

def LiteralGraphMixedOnly21 {r : ℤ} (f : TermsAt (glue F) r) : Prop :=
  ∀ {x y : S ⊕ T} {n : ℤ}, graphNonMixedEndpoints21 x y →
    ∀ (v : Walk (glue F) x y) (h : v.deg+r=n), f v h = 0

theorem literalGraphMixedOnly_front_zero21 {x y : S ⊕ T} {r n : ℤ}
    (f : TermsAt (glue F) r) (hf : LiteralGraphMixedOnly21 F f)
    (hxy : graphNonMixedEndpoints21 x y) (w : Walk (glue F) x y)
    (h : w.deg+r+1=n) : front f w h = 0 := by
  cases w with
  | nil => rfl
  | @cons m y p a v =>
    rw [front_cons]
    by_cases hm : graphNonMixedEndpoints21 x m
    · have hz : f (n:=v.deg+r) v rfl = 0 := hf hm v rfl
      rw [hz,map_zero]
      simp [twist]
    · cases x <;> cases m <;> cases y
      all_goals first
        | exact (hm trivial).elim
        | exact False.elim hxy
        | simp [glue,times,twist]

theorem literalGraphMixedOnly_final_zero21 {x y z : S ⊕ T} {p r n : ℤ}
    (f : TermsAt (glue F) r) (hf : LiteralGraphMixedOnly21 F f)
    (hxz : graphNonMixedEndpoints21 x z) (v : Walk (glue F) y z)
    (a : ((glue F).hom x y).X p) (h : v.deg+(p-1+0)+r+1=n) :
    finalFace f v a h = 0 := by
  unfold finalFace
  by_cases hm : graphNonMixedEndpoints21 y z
  · have hz : f (n:=v.deg+r) v rfl = 0 := hf hm v rfl
    have e : (v.deg+r)+p=n := by omega
    let back (c : ((glue F).hom y z).X (v.deg+r)) : ((glue F).hom x z).X n :=
      -twist (v.deg+r) ((glue F).m (a:=x) (b:=y) (c:=z) e c a)
    change back (f (n:=v.deg+r) v rfl) = 0
    exact (congrArg back hz).trans (by
      dsimp only [back]
      rw [map_zero,LinearMap.zero_apply,DiagonalEnriched.twist_zero,neg_zero])
  · cases x <;> cases y <;> cases z
    all_goals first
      | exact (hm trivial).elim
      | exact False.elim hxz
      | simp [glue,times,twist]

#print axioms LiteralGraphMixedOnly21
#print axioms literalGraphMixedOnly_front_zero21
#print axioms literalGraphMixedOnly_final_zero21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
