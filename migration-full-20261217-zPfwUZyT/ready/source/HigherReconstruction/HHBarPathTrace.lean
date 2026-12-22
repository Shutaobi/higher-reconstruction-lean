import HigherReconstruction.HHBarComparePath

/-!
# §§4–5: what is, and is not, canonical in zigzag comparison

Given the two endpoint coordinate systems, equality on cohomology of the
two paths is equivalent to equality of the unary maps of any two lifts.
This proves independence of all intervening choices, including choices
of gauge primitives, at unary level. No equality of higher components
is asserted. Composition and the constant path are checked explicitly.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
  HigherReconstruction.BarBianchi HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.HHBarMap
open DGSide DGSide.Lift
open scoped TensorProduct
universe u
variable {k I J R S Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [Ring Q] [Algebra k Q] {M : Model k I R} {N : Model k J S}
  {X Y Z : AlgebraDG k}


variable {V : Words k I →ₗ[k] X.T} {W : Words k J →ₗ[k] Y.T}
  {L : Type u} {D : Model k L Q} {A₀ : Words k L →ₗ[k] Z.T}
  {ta : Taylor M X.W X.d V} {tb : Taylor N Y.W Y.d W} {tc : Taylor D Z.W Z.d A₀}
  {m : ∀ i, M.m [i] = 0} {n : ∀ j, N.m [j] = 0} {l : ∀ j, D.m [j] = 0}
  {p r : Zigzag X Y} {a b : Rebase.Arrow M N}

def Traces (p : Zigzag X Y) (ta : Taylor M X.W X.d V) (tb : Taylor N Y.W Y.d W)
    (m : ∀ i, M.m [i] = 0) (n : ∀ j, N.m [j] = 0) (a : Rebase.Arrow M N) : Prop :=
  ∀ q (x : Top k M.g q), classes tb n q (topUnary q a.grade x) =
    p.equiv (q+1) (classes ta m q x)

namespace Traces

theorem independent (ea : Traces p ta tb m n a) (eb : Traces r ta tb m n b)
    (ub : ∀ q, Function.Bijective (classes tb n q))
    (e : ∀ i, p.equiv i = r.equiv i) : unary a.f = unary b.f := by
  apply layer_ext (g:=M.g)
  intro q x
  have u : topUnary q a.grade x = topUnary q b.grade x := by
    apply (ub q).injective
    rw [ea q x,eb q x,e]
  exact congrArg (out k N.g q) u

theorem same_iff (ea : Traces p ta tb m n a) (eb : Traces r ta tb m n b)
    (ua : ∀ q, Function.Bijective (classes ta m q))
    (ub : ∀ q, Function.Bijective (classes tb n q)) :
    unary a.f = unary b.f ↔ ∀ i, p.equiv i = r.equiv i := by
  refine ⟨fun e i => ?_,independent ea eb ub⟩
  have aux (q : ℤ) : p.equiv (q+1) = r.equiv (q+1) := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨x,hx⟩ := (ua q).surjective y
    have u : topUnary q a.grade x = topUnary q b.grade x := by
      apply Subtype.ext
      exact LinearMap.congr_fun e x.val
    rw [← hx,← ea q x,← eb q x,u]
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
  exact aux j

theorem constant {a₀ : Rebase.Arrow M M} (ea : Traces (Zigzag.nil X) ta ta m m a₀)
    (ua : ∀ q, Function.Bijective (classes ta m q)) :
    unary a₀.f = LinearMap.id := by
  apply layer_ext (g:=M.g)
  intro q x
  have u : topUnary q a₀.grade x = x := by
    apply (ua q).injective
    rw [ea q x,Zigzag.equiv_nil]; rfl
  exact congrArg (out k M.g q) u

theorem comp {s : Zigzag Y Z} {t : Zigzag X Z}
    {c : Rebase.Arrow N D} {d : Rebase.Arrow M D}
    (ea : Traces p ta tb m n a) (ec : Traces s tb tc n l c)
    (ed : Traces t ta tc m l d) (uc : ∀ q, Function.Bijective (classes tc l q))
    (e : ∀ i, t.equiv i = (p.equiv i).trans (s.equiv i)) :
    unary d.f = (unary c.f).comp (unary a.f) := by
  apply layer_ext (g:=M.g)
  intro q x
  have u : topUnary q d.grade x = topUnary q c.grade (topUnary q a.grade x) := by
    apply (uc q).injective
    rw [ed q x,ec q _,ea q x,e,LinearEquiv.trans_apply]
  exact congrArg (out k D.g q) u

end Traces

#print axioms Traces.same_iff
#print axioms Traces.constant
#print axioms Traces.comp
end HigherReconstruction.HHPrimitive.COS
