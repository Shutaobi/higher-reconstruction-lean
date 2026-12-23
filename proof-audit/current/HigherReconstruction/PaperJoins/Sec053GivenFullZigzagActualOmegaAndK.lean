import HigherReconstruction.IWWindow
import HigherReconstruction.D5GeoDGPath
import HigherReconstruction.PaperJoins.Sec053SignedWindowCriterion

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Represents
open HHPrimitive HHPrimitive.COS Periodic D5Contact.Formal.Geometry
open ResidueDual ResidueDual.Series PeriodFold
attribute [local instance] Series.isLocal Series.isNoetherian
universe u

private theorem givenWindow53 {k Λ Γ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [Ring Γ] [Algebra k Γ] (W : HAdjoin.Data k Λ) (V : HAdjoin.Data k Γ)
    (φ : W.words.fragment.H0 ≃ₐ[k] V.words.fragment.H0)
    (z : Zigzag (full W) (full V))
    (hz : ∀ x, fullH0 V (z.equiv 0 x) = φ (fullH0 W x)) : windowOver W V φ := by
  refine ⟨z.window (-1), ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := ((full W).windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl).surjective y
  rw [z.window_natural, fullH0_natural, fullH0_natural, hz]

set_option maxRecDepth 6200 in
set_option maxHeartbeats 1800000 in
/-- The *given* full dg zigzag acts on the two actual H⁻¹ coordinates as one
central unit times the intrinsic map for its prescribed ordinary marking.
The two manuscript K-sets therefore compare in the target's original chart.
Neither identity of normalizations nor equality of two ternary cocycles is an input. -/
theorem givenOriginalZigzagReadAndK53
    {k Λ Γ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Ring Γ] [Algebra k Γ]
    {W : HAdjoin.Data k Λ} {V : HAdjoin.Data k Γ}
    {P : Pack k W.words.fragment.H0} {Q : Pack k V.words.fragment.H0}
    (p : Represents W P) (r : Represents V Q)
    (φ : W.words.fragment.H0 ≃ₐ[k] V.words.fragment.H0)
    (z : Zigzag (full W) (full V))
    (hz : ∀ x, fullH0 V (z.equiv 0 x) = φ (fullH0 W x)) :
    (∃! u : (Subring.center Q.R)ˣ, ∀ x : H (full W) (-1),
      r.e (z.equiv (-1) x) =
        (u : Subring.center Q.R) • (P.chart.intrinsic Q.chart φ).dual (p.e x)) ∧
    (P.chart.intrinsic Q.chart φ).change.transportEquiv '' p.line = r.line := by
  let loc := P.chart.intrinsic Q.chart φ
  let e := (((z.equiv (-1)).symm).trans p.e).trans loc.dual
  have ev (x : H (full W) (-1)) : e (z.equiv (-1) x) = loc.dual (p.e x) := by
    change loc.dual (p.e ((z.equiv (-1)).symm (z.equiv (-1) x))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hzero (a : W.words.fragment.H0) :
      z.equiv 0 ((fullH0 W).symm a) = (fullH0 V).symm (φ a) := by
    apply (fullH0 V).injective
    rw [hz, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let transported : Represents V Q := {
    e := e
    left := by
      intro a x
      obtain ⟨a,rfl⟩ := φ.surjective a
      obtain ⟨x,rfl⟩ := (z.equiv (-1)).surjective x
      rw [← hzero a, ← Graded.path_mul, ev, ev, p.left]
      exact loc.change.coeff.left a (p.e x)
    right := by
      intro x a
      obtain ⟨x,rfl⟩ := (z.equiv (-1)).surjective x
      obtain ⟨a,rfl⟩ := φ.surjective a
      rw [← hzero a, ← Graded.path_mul, ev, ev, p.right]
      exact loc.change.coeff.right (p.e x) a }
  have read (x : H (full W) (-1)) :
      transported.e (z.equiv (-1) x) = loc.dual (p.e x) := ev x
  constructor
  · obtain ⟨u,hu,uniqueUnit⟩ := transported.unit r
    refine ⟨u, ?_, ?_⟩
    · intro x
      exact (hu (z.equiv (-1) x)).trans
        (congrArg (fun y : Omega k Q.R => (u : Subring.center Q.R) • y) (read x))
    · intro u' h
      apply uniqueUnit
      intro y
      obtain ⟨x,rfl⟩ := (z.equiv (-1)).surjective y
      exact (h x).trans
        (congrArg (fun v : Omega k Q.R => (u' : Subring.center Q.R) • v) (read x).symm)
  · exact (p.first r φ).mp (givenWindow53 W V φ z hz)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2600000 in
/-- In ordinary algebraic Hochschild cohomology, for every pair of section
choices on each side, the original signed generators give the same cyclic
submodule after transport by exactly the ordinary marking of z. -/
theorem givenOriginalZigzagOrdinaryK53
    {k Λ Γ D E : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Ring Γ] [Algebra k Γ]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    [Ring E] [Algebra k E] [Algebra (O k) E] [IsScalarTower k (O k) E]
    (W : HAdjoin.Data k Λ) (V : HAdjoin.Data k Γ)
    [Nontrivial W.words.fragment.H0] [Nontrivial V.words.fragment.H0]
    (F : Parameter k W.words.fragment.H0 D) (G : Parameter k V.words.fragment.H0 E)
    (φ : W.words.fragment.H0 ≃ₐ[k] V.words.fragment.H0)
    (s : (balanced W).Choice) (r : (balanced V).Choice)
    (p : PeifferBridge.Coefficients (balanced W) s F.actions)
    (q : PeifferBridge.Coefficients (balanced V) r G.actions)
    (t : (balanced W).Choice) (v : (balanced V).Choice)
    (z : Zigzag (full W) (full V))
    (hz : ∀ x, fullH0 V (z.equiv 0 x) = φ (fullH0 W x)) :
    F.phiStar G φ 3 '' F.canonicalCyclic (-(p.cycle t)) =
      G.canonicalCyclic (-(q.cycle v)) :=
  (F.phiStar_orbit G φ _ _).mpr
    ((SignedCriterionPC.window_iff_sameSignedLine W V F G φ s r p q t v).mp
      (givenWindow53 W V φ z hz))

#print axioms givenOriginalZigzagReadAndK53
#print axioms givenOriginalZigzagOrdinaryK53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Represents
end
