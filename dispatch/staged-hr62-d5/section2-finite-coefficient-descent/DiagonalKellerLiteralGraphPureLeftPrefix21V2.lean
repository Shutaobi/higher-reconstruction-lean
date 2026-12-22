import HigherReconstruction.DiagonalKellerWalkScanPrefix21
import HigherReconstruction.DiagonalGraphTable

/-! The A-block contribution to the original graph differential.
On a word starting in B, every genuinely internal face and the
first outer face vanish. The prefix scan below stops before an
actual nonempty suffix, so it contains no last outer face. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk DiagonalWeights

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

def LiteralGraphStartsRightZero21 {r : ℤ} (f : TermsAt (glue F) r) : Prop :=
  ∀ {b : T} {z : S ⊕ T} {n : ℤ} (w : Walk (glue F) (.inr b) z)
    (h : w.deg+r=n), f w h=0

theorem literalGraphStartsRightZero_front21 {b : T} {z : S ⊕ T} {r n : ℤ}
    (f : TermsAt (glue F) r) (hf : LiteralGraphStartsRightZero21 F f)
    (w : Walk (glue F) (.inr b) z) (h : w.deg+r+1=n) :
    front f w h = 0 := by
  cases w with
  | nil => rfl
  | cons a u =>
    rw [front_cons]
    have hz : f (n:=u.deg+r) u rfl = 0 := hf u rfl
    rw [hz,map_zero,DiagonalEnriched.twist_zero]

theorem literalGraphStartsRightZero_inside21 {b : T} {x y z : S ⊕ T} {p r n : ℤ}
    (f : TermsAt (glue F) r) (hf : LiteralGraphStartsRightZero21 F f)
    (v : Walk (glue F) y z) (a : ((glue F).hom x y).X p)
    (u : Walk (glue F) (.inr b) x) (h : v.deg+(p-1+u.deg)+r+1=n) :
    inside f v a u h = 0 := by
  unfold inside Table.Walk.Slot
  calc
    _ = -twist (v.deg+r) (0 : ((glue F).hom (.inr b) z).X n) :=
      congrArg (fun c : ((glue F).hom (.inr b) z).X n => -twist (v.deg+r) c) (hf (n:=n) _ _)
    _ = 0 := by rw [DiagonalEnriched.twist_zero,neg_zero]

private theorem literalGraphStartsRightZero_collapse21 {b : T} {w x y z : S ⊕ T} {p q r n : ℤ}
    (f : TermsAt (glue F) r) (hf : LiteralGraphStartsRightZero21 F f)
    (v : Walk (glue F) y z) (a : ((glue F).hom x y).X p)
    (c : ((glue F).hom w x).X q) (u : Walk (glue F) (.inr b) w)
    (h : v.deg+(p-1+(q-1+u.deg))+r+1=n) :
    collapse f v a c u h = 0 := by
  unfold collapse Table.Walk.Slot
  exact (congrArg (twist (v.deg+r+(p-1))) (hf (n:=n) _ _)).trans
    (DiagonalEnriched.twist_zero _)

private theorem literalGraphStartsRightZero_following_appendCons21 {b : T}
    {w x y z d : S ⊕ T} {p q r n : ℤ}
    (f : TermsAt (glue F) r) (hf : LiteralGraphStartsRightZero21 F f)
    (v : Walk (glue F) y z) (a : ((glue F).hom x y).X p) (m : Walk (glue F) w x)
    (c : ((glue F).hom d w).X q) (u : Walk (glue F) (.inr b) d)
    (h : v.deg+(p-1+(m.append (cons c u)).deg)+r+1=n) :
    following f v a (m.append (cons c u)) h = 0 := by
  cases m with
  | nil => exact literalGraphStartsRightZero_collapse21 F f hf v a c u h
  | cons a' m =>
    exact literalGraphStartsRightZero_collapse21 F f hf v a a' (m.append (cons c u)) h

theorem literalGraphStartsRightZero_scanPrefix21 {b : T} {w x y z : S ⊕ T} {q r n : ℤ}
    (f : TermsAt (glue F) r) (hf : LiteralGraphStartsRightZero21 F f)
    (c : ((glue F).hom w x).X q) (u : Walk (glue F) (.inr b) w) (m : Walk (glue F) x y) :
    ∀ (v : Walk (glue F) y z) (h : v.deg+m.deg+(cons c u).deg+r+1=n),
      ordinaryWalkScanPrefix21 f v m (cons c u) h = 0 := by
  induction m with
  | nil =>
    intro v h
    rfl
  | @cons d y p a m ih =>
    intro v h
    have he : v.deg+(p-1+(m.append (cons c u)).deg)+r+1=n := by
      rw [deg_append]
      rw [deg_cons] at h
      omega
    let v' := v.append (cons a (.nil d))
    have hs : v'.deg+m.deg+(cons c u).deg+r+1=n := by
      dsimp only [v']
      rw [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    change inside f v a (m.append (cons c u)) he +
      following f v a (m.append (cons c u)) he +
      ordinaryWalkScanPrefix21 f v' m (cons c u) hs = 0
    rw [literalGraphStartsRightZero_inside21 F f hf,
      literalGraphStartsRightZero_following_appendCons21 F f hf,ih]
    simp only [zero_add]

#print axioms LiteralGraphStartsRightZero21
#print axioms literalGraphStartsRightZero_front21
#print axioms literalGraphStartsRightZero_inside21
#print axioms literalGraphStartsRightZero_scanPrefix21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
