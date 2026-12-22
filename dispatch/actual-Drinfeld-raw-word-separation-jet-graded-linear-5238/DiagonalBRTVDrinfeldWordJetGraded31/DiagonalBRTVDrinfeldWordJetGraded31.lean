import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawBlock31

/-! Graded linear maps with redundant target indices. These are used
for an actual free-word separating dg representation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordJet31
open ExactDrinfeldFreeModel31 (LiteralWordLinear31)
open DiagonalWeights (twist)
open DiagonalTower (Cochain Chain)
universe u w
variable {k : Type u} [Field k]

abbrev JetGraded31 (U V : ℤ → LiteralWordLinear31 k) (p : ℤ) :=
  ∀ a b : ℤ, PLift (p+a=b) → ((U a).V →ₗ[k] (V b).V)

variable {U V W Z : ℤ → LiteralWordLinear31 k}

theorem jetGraded_ext31 {p : ℤ} {f g : JetGraded31 U V p}
    (h : ∀ a b (e : p+a=b) x, f a b ⟨e⟩ x = g a b ⟨e⟩ x) : f = g := by
  funext a b e
  apply LinearMap.ext
  intro x
  cases e with
  | up e => exact h a b e x

def jetGradComp31 {p q n : ℤ} (e : p+q=n) (f : JetGraded31 V W p)
    (g : JetGraded31 U V q) : JetGraded31 U W n :=
  fun a b h => (f (q+a) b ⟨by have := h.down; omega⟩).comp (g a (q+a) ⟨rfl⟩)

theorem jetGradComp_at31 {p q n : ℤ} (e : p+q=n) (f : JetGraded31 V W p)
    (g : JetGraded31 U V q) {a b c : ℤ} (h : n+a=b) (hc : q+a=c) (x : (U a).V) :
    jetGradComp31 e f g a b ⟨h⟩ x = f c b ⟨by omega⟩ (g a c ⟨hc⟩ x) := by
  subst c
  rfl

def jetGradId31 (U : ℤ → LiteralWordLinear31 k) : JetGraded31 U U 0 :=
  fun a b h => (show a=b by have := h.down; omega) ▸ LinearMap.id

theorem jetGradComp_idLeft31 {p : ℤ} (f : JetGraded31 U V p) :
    jetGradComp31 (zero_add p) (jetGradId31 V) f = f := by
  apply jetGraded_ext31
  intro a b h x
  rw [jetGradComp_at31 _ _ _ h h]
  rfl

theorem jetGradComp_idRight31 {p : ℤ} (f : JetGraded31 U V p) :
    jetGradComp31 (add_zero p) f (jetGradId31 U) = f := by
  apply jetGraded_ext31
  intro a b h x
  rw [jetGradComp_at31 _ _ _ h (zero_add a)]
  rfl

theorem jetGradComp_assoc31 {p q r n m s : ℤ} (a : p+q=n) (b : n+r=m)
    (c : q+r=s) (d : p+s=m) (f : JetGraded31 W Z p) (g : JetGraded31 V W q)
    (h : JetGraded31 U V r) :
    jetGradComp31 b (jetGradComp31 a f g) h = jetGradComp31 d f (jetGradComp31 c g h) := by
  apply jetGraded_ext31
  intro i j hj x
  rw [jetGradComp_at31 b _ _ hj rfl,jetGradComp_at31 a _ _ _ rfl,
    jetGradComp_at31 d _ _ hj (show s+i=q+(r+i) by omega),jetGradComp_at31 c _ _ _ rfl]

#print axioms jetGraded_ext31
#print axioms jetGradComp31
#print axioms jetGradComp_at31
#print axioms jetGradId31
#print axioms jetGradComp_idLeft31
#print axioms jetGradComp_idRight31
#print axioms jetGradComp_assoc31
end HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordJet31
end
