import HigherReconstruction.HHBCAnchorPath
/-! A literal singleton-row test for the given marked path. The only
cohomology condition on a column is its *source* interpretation. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor
open BarTriangular BarCoderivation HHBarMap COS
universe u
variable {k : Type u} [Field k] {X Y : Live k}
  {F : ∀ X : Live k, Frame X} {p : Zigzag X.val Y.val}
  (T : Transfers F (X:=X) (Y:=Y) p)

theorem literal_unary (f : List (F X).I → Letters k (F Y).I)
    (same : ∀ j, f [j] = (traverse F T).f [j]) :
    unary f = (transport F (X:=X) (Y:=Y) p).toLinearMap := by
  rw [← (traverse F T).unary_eq]
  apply Finsupp.lhom_ext
  intro j r
  rw [show Finsupp.single j r = r • Finsupp.single j (1:k) by simp,
    map_smul,map_smul,unary_single,unary_single,same]

theorem literal_mark (f : List (F X).I → Letters k (F Y).I)
    (same : ∀ j, f [j] = (traverse F T).f [j]) (i : ℤ) (a : Letters k (F X).I) :
    ((F Y).mark (unary f a)) i = p.equiv i (((F X).mark a) i) := by
  rw [literal_unary T f same]
  change ((F Y).mark ((F Y).mark.symm
    ((DFinsupp.mapRange.linearEquiv fun i => p.equiv i) ((F X).mark a)))) i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem literal_column (f : List (F X).I → Letters k (F Y).I)
    (same : ∀ j, f [j] = (traverse F T).f [j]) (j : (F X).I) (i : ℤ) (x : H X.val i)
    (readSource : ((F X).mark (Finsupp.single j 1)) i = x) :
    ((F Y).mark (f [j])) i = p.equiv i x := by
  rw [← unary_single f j,literal_mark T f same,readSource]

theorem literal_unit (f : List (F X).I → Letters k (F Y).I)
    (same : ∀ j, f [j] = (traverse F T).f [j]) :
    f [(F X).unit] = Finsupp.single (F Y).unit 1 :=
  (same _).trans (traverse F T).st.unit

#print axioms literal_unary
#print axioms literal_column
#print axioms literal_unit
end HigherReconstruction.HHPrimitive.Anchor
end
