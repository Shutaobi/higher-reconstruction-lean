import HigherReconstruction.DiagonalKellerLiteralGraphMixedOnlyOuter21

/-! The source and output labels of the native Slot evaluator do not
move under a unary derivative or binary merge. Recursing on its
actual suffix, the exceptional last face is the proven outer face.
Thus the full signed RHS preserves support on the original mixed
ordered endpoints, including arbitrarily long words. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk DiagonalWeights

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

theorem literalGraphMixedOnly_following_zero21 {x y z d : S ⊕ T} {p r n : ℤ}
    (f : TermsAt (glue F) r) (hf : LiteralGraphMixedOnly21 F f)
    (hxz : graphNonMixedEndpoints21 x z) (v : Walk (glue F) y z)
    (a : ((glue F).hom d y).X p) (u : Walk (glue F) x d)
    (h : v.deg+(p-1+u.deg)+r+1=n) : following f v a u h = 0 := by
  cases u with
  | nil => exact literalGraphMixedOnly_final_zero21 F f hf hxz v a h
  | cons b u =>
    rw [following_cons]
    unfold collapse Walk.Slot
    rw [hf hxz,DiagonalEnriched.twist_zero]

theorem literalGraphMixedOnly_scan_zero21 {x y z : S ⊕ T} {r n : ℤ}
    (f : TermsAt (glue F) r) (hf : LiteralGraphMixedOnly21 F f)
    (hxz : graphNonMixedEndpoints21 x z) (u : Walk (glue F) x y) :
    ∀ (v : Walk (glue F) y z) (h : v.deg+u.deg+r+1=n), scan f v u h = 0 := by
  induction u with
  | nil =>
    intro v h
    exact scan_nil f v h
  | cons a u ih =>
    intro v h
    have hi : inside f v a u h = 0 := by
      unfold inside Walk.Slot
      rw [hf hxz,DiagonalEnriched.twist_zero,neg_zero]
    rw [scan_cons,hi,literalGraphMixedOnly_following_zero21 F f hf hxz,ih]
    simp only [zero_add]

theorem literalGraphMixedOnly_rhs_zero21 {x z : S ⊕ T} {r n : ℤ}
    (f : TermsAt (glue F) r) (hf : LiteralGraphMixedOnly21 F f)
    (hxz : graphNonMixedEndpoints21 x z) (u : Walk (glue F) x z) (h : u.deg+r+1=n) :
    rhs f u h = 0 := by
  unfold rhs
  rw [literalGraphMixedOnly_front_zero21 F f hf hxz,literalGraphMixedOnly_scan_zero21 F f hf hxz,zero_add]

#print axioms literalGraphMixedOnly_following_zero21
#print axioms literalGraphMixedOnly_scan_zero21
#print axioms literalGraphMixedOnly_rhs_zero21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
