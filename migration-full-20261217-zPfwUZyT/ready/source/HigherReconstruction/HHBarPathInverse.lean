import HigherReconstruction.HHBarPathTrace

/-!
# §§4–5: inverse on bare A∞ arrows between distinct coefficient algebras

Here no H⁰ algebra identification is assumed or manufactured. The inverse
is the actual triangular inverse on the tensor coalgebra, followed by
projection to cogenerators. Its path transport in each degree is inverse
to the prescribed one.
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

open HigherReconstruction.BarStageRestriction HigherReconstruction.BarConcreteLifting

namespace Bare

theorem inverse (a : Rebase.Arrow M N) (bij : Function.Bijective (unary a.f)) :
    ∃ b : Rebase.Arrow N M, b.f [] = 0 ∧
      (expand b.f).comp (expand a.f) = LinearMap.id ∧
      (expand a.f).comp (expand b.f) = LinearMap.id := by
  let u := LinearEquiv.ofBijective (unary a.f) bij
  have diag : ∀ i, a.f [i] = u (Finsupp.single i 1) := fun i => (unary_single a.f i).symm
  let G := (inverseIso a.f u diag).symm.toLinearMap
  have one : G 1 = 1 := inverse_coaugmentation a.f u diag
  have eg : expand (extract G) = G :=
    expand_extract G one (LinearMap.ext (inverse_is_coalgebra a.f u diag))
  have gr : Graded N.g M.g (extract G) := by
    intro w _ i hi
    have e : HigherReconstruction.BarTriangular.project M.g (degree N.g w) (G (word w)) =
        G (HigherReconstruction.BarTriangular.project N.g (degree N.g w) (word w)) :=
      inverse_commutes_project a.f M.g N.g a.grade u diag _ _
    rw [project_grade _ (word_grade _ _),if_pos rfl] at e
    have nz := Finsupp.mem_support_iff.mp hi
    rw [extract,corestrict_coeff,coeff_eval,← e] at nz
    change (Finsupp.filter (fun x => degree M.g (FreeMonoid.toList x) = degree N.g w)
      (G (word w))) (FreeMonoid.ofList [i]) ≠ 0 at nz
    rw [Finsupp.filter_apply] at nz
    split at nz
    next h =>
      change degree M.g [i] = degree N.g w at h
      simpa [degree] using h
    next => exact (nz rfl).elim
  have st : Strict N.u M.u (extract G) := by
    have unit : G (word [N.u]) = word [M.u] := inverse_unit a.f u diag a.strict.unit
    refine ⟨by rw [extract,unit,corestrict_word],?_⟩
    intro w hw hn
    apply Finsupp.ext
    intro i
    rw [extract,corestrict_coeff,coeff_eval,Finsupp.zero_apply]
    by_contra nz
    have g : G (word w) ∈ Degenerate k M.u :=
      inverse_preserves_degenerate a.f u diag a.strict.higher a.strict.unit (supported_word ⟨hw,hn⟩)
    have he := (Finsupp.mem_supported k _).mp g (Finsupp.mem_support_iff.mpr nz)
    exact (by simp : ¬ 2 ≤ [i].length) he.2
  have comm : M.b.comp G = G.comp N.b :=
    LinearMap.ext (inverse_commutes a.f u diag M.b N.b a.commute)
  let b : Rebase.Arrow N M := ⟨extract G,gr,st,by rw [eg,comm]⟩
  refine ⟨b,extract_empty one,?_,?_⟩
  · change (expand (extract G)).comp _ = _
    rw [eg]
    exact LinearMap.ext fun x => (inverseIso a.f u diag).symm_apply_apply x
  · change (expand a.f).comp (expand (extract G)) = _
    rw [eg]
    exact LinearMap.ext fun x => (inverseIso a.f u diag).apply_symm_apply x

theorem right_on_layer (a : Rebase.Arrow M N) (b : Rebase.Arrow N M)
    (e : (expand a.f).comp (expand b.f) = LinearMap.id)
    (q : ℤ) (x : Top k N.g q) : topUnary q a.grade (topUnary q b.grade x) = x := by
  apply Subtype.ext
  apply read_letter_eq
  change letter (unary a.f (unary b.f x.val)) = letter x.val
  rw [← HHPrimitive.expand_letter,← HHPrimitive.expand_letter,← LinearMap.comp_apply,e,
    LinearMap.id_apply]

end Bare

variable {V : Words k I →ₗ[k] X.T} {W : Words k J →ₗ[k] Y.T}

theorem compare_iso (p : Zigzag X Y) (ta : Taylor M X.W X.d V) (tb : Taylor N Y.W Y.d W)
    (m : ∀ i, M.m [i] = 0) (n : ∀ j, N.m [j] = 0)
    (ua : ∀ q, Function.Bijective (classes ta m q))
    (ub : ∀ q, Function.Bijective (classes tb n q)) :
    ∃ (a : Rebase.Arrow M N) (b : Rebase.Arrow N M), a.f [] = 0 ∧ b.f [] = 0 ∧
      (expand b.f).comp (expand a.f) = LinearMap.id ∧
      (expand a.f).comp (expand b.f) = LinearMap.id ∧ Traces p ta tb m n a ∧
      ∀ q (x : Top k N.g q), classes ta m q (topUnary q b.grade x) =
        (p.equiv (q+1)).symm (classes tb n q x) := by
  obtain ⟨a,z,bij,trace⟩ := compare_path p ta tb m n ua ub
  obtain ⟨b,z',l,r⟩ := Bare.inverse a bij
  refine ⟨a,b,z,z',l,r,trace,?_⟩
  intro q x
  apply (p.equiv (q+1)).injective
  rw [LinearEquiv.apply_symm_apply,← trace q _,Bare.right_on_layer a b r]

#print axioms Bare.inverse
#print axioms compare_iso
end HigherReconstruction.HHPrimitive.COS
