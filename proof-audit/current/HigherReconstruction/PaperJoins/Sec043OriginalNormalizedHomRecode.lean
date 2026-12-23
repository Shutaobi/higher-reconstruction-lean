import HigherReconstruction.PaperJoins.Sec053OneObjectCOSWholeBarChain

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectSigns

open BarTriangular BarCoderivation BarVariation HHBarMap
universe u
variable {k J R : Type u} [Field k] [Ring R] [Algebra k R]
variable {Y : AlgebraDG k} (B : HomBasis Y)

/-- Normalized, strictly unital maps of the two actual conilpotent bar
coalgebras, in the indicated homogeneous target basis. No minimal or
nonpositive target, presentation over R, or finiteness is assumed. -/
abbrev normalizedRawHom43 (M : Model k J R) :=
  { f : List J → Letters k B.I // f [] = 0 ∧ Graded M.g B.g f ∧
    Strict M.u B.u₀ f ∧ B.raw.b.comp (expand f) = (expand f).comp M.b }

private theorem ev_supported43 (x : Letters k B.I) (n : ℤ)
    (hx : ∀ a ∈ x.support, B.g a + 1 = n) : B.ev x ∈ Y.W n := by
  classical
  have e : x.sum (fun a c => c • Finsupp.single a (1:k)) = x := by
    simp only [Finsupp.smul_single', mul_one, Finsupp.sum_single]
  rw [← e, map_finsuppSum]
  apply Submodule.sum_mem
  intro a ha
  change B.ev (x a • Finsupp.single a (1 : k)) ∈ Y.W n
  rw [map_smul, B.ev_single]
  exact (Y.W n).smul_mem _ (by simpa only [hx a ha] using B.grade a)

/-- The forward conversion, including all four normalizations on the genuine
same Y, not merely an iff about the chain equation. -/
theorem evalRows_taylor43 (M : Model k J R) (f : normalizedRawHom43 B M) :
    Taylor M Y.W Y.d (evalRows B f.val) where
  empty := by rw [evalRows_word B f.val f.property.1, f.property.1, map_zero]
  grade w := by
    rw [evalRows_word B f.val f.property.1]
    by_cases hw : w = []
    · subst w
      rw [f.property.1, map_zero]
      exact (Y.W _).zero_mem
    · exact ev_supported43 B (f.val w) _ (fun a ha =>
        congrArg (fun n : ℤ => n+1) (f.property.2.1 w hw a ha))
  unit := by rw [evalRows_word B f.val f.property.1, f.property.2.2.1.unit, B.one_ev]
  strict w hu hn := by
    rw [evalRows_word B f.val f.property.1, f.property.2.2.1.higher w hu hn, map_zero]
  chain := (wholeBarChain_iff_native B M f.val f.property.2.1 f.property.1).mp f.property.2.2.2

/-- A bijection of ordinary hom sets: actual Taylor rows, not their
homotopy classes. Its inverse acts on words by the original B.b.repr. -/
def normalizedRawHomEquivTaylor43 (M : Model k J R) :
    normalizedRawHom43 B M ≃ {p : Words k J →ₗ[k] Y.T // Taylor M Y.W Y.d p} := by
  let t : normalizedRawHom43 B M → {p : Words k J →ₗ[k] Y.T // Taylor M Y.W Y.d p} :=
    fun f => ⟨evalRows B f.val, evalRows_taylor43 B M f⟩
  refine Equiv.ofBijective t ⟨?_, ?_⟩
  · intro f g h
    apply Subtype.ext
    funext w
    apply B.ev.injective
    have e := congrArg (fun p : {p : Words k J →ₗ[k] Y.T // Taylor M Y.W Y.d p} =>
      p.val (word w)) h
    change evalRows B f.val (word w) = evalRows B g.val (word w) at e
    exact (evalRows_word B f.val f.property.1 w).symm.trans
      (e.trans (evalRows_word B g.val g.property.1 w))
  · intro p
    obtain ⟨f, ⟨z,G,U,E,_⟩, _⟩ := uniqueRowsOfTaylor B M p.val p.property
    have chain : B.raw.b.comp (expand f) = (expand f).comp M.b :=
      (wholeBarChain_iff_native B M f G z).mpr (by rw [E]; exact p.property.chain)
    exact ⟨⟨f,z,G,U,chain⟩, Subtype.ext E⟩

theorem normalizedRawHom_word43 (M : Model k J R) (f : normalizedRawHom43 B M) (w : List J) :
    ((normalizedRawHomEquivTaylor43 B M) f).val (word w) = B.ev (f.val w) :=
  evalRows_word B f.val f.property.1 w

theorem normalizedRawHom_inverse_word43 (M : Model k J R)
    (p : {p : Words k J →ₗ[k] Y.T // Taylor M Y.W Y.d p}) (w : List J) :
    ((normalizedRawHomEquivTaylor43 B M).symm p).val w = B.b.repr (p.val (word w)) := by
  let e := normalizedRawHomEquivTaylor43 B M
  apply B.ev.injective
  have h := congrArg (fun t : {p : Words k J →ₗ[k] Y.T // Taylor M Y.W Y.d p} =>
    t.val (word w)) (e.apply_symm_apply p)
  exact ((normalizedRawHom_word43 B M (e.symm p) w).symm.trans h).trans
    (B.b.repr.symm_apply_apply _).symm

/-- On every vector in the actual suspended q-layer the underlying cycle is
the physical first component. Thus for the COS unit the quotient map here
is H^(q+1)(rho^1), not an independently selected cohomology isomorphism. -/
theorem normalizedRawHom_unaryCycle43 (M : Model k J R) (m : ∀ a, M.m [a] = 0)
    (f : normalizedRawHom43 B M) (q : ℤ) (x : Top k M.g q) :
    (unaryLift ((normalizedRawHomEquivTaylor43 B M) f).property m q x).val =
      B.ev (unary f.val (out k M.g q x)) := by
  let y := out k M.g q x
  change B.ev (BarVariation.taylor f.val (letter y)) = B.ev (unary f.val y)
  have h := LinearMap.congr_fun (corestrict_expand f.val) (letter y)
  change corestrict (expand f.val (letter y)) = BarVariation.taylor f.val (letter y) at h
  rw [expand_letter] at h
  exact congrArg B.ev (h.symm.trans (LinearMap.congr_fun Model.corestrict_letter_id (unary f.val y)))

#print axioms evalRows_taylor43
#print axioms normalizedRawHomEquivTaylor43
#print axioms normalizedRawHom_word43
#print axioms normalizedRawHom_inverse_word43
#print axioms normalizedRawHom_unaryCycle43

end HigherReconstruction.HHPrimitive.COS.OneObjectSigns
end
