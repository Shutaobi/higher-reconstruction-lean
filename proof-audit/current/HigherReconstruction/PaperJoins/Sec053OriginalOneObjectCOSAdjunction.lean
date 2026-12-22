import HigherReconstruction.HHCOSInput
import HigherReconstruction.HHCOSHomModel

noncomputable section
namespace HigherReconstruction.HHPrimitive.COS

open HigherReconstruction.BarTriangular HigherReconstruction.HHBarMap
open HigherReconstruction.HHBarMap.DGSide
universe u

/-- One-object reading of an actual strict-unital COS adjunction. Its unit is
the adjoint of the identity of the representing dg algebra, not a map into
either of the two comparison targets. Naturality is needed only on basis words. -/
theorem hasEnvelope_of_oneObjectAdjunction
    {k A R : Type u} [Field k] [Ring R] [Algebra k R]
    (M : Model k A R) (m : ∀ a, M.m [a] = 0) (D : AlgebraDG k)
    (adj : ∀ Y : AlgebraDG k, StrictDG D.W D.d Y.W Y.d ≃
      {p : Words k A →ₗ[k] Y.T // Taylor M Y.W Y.d p})
    (post : ∀ (X Y : AlgebraDG k) (l : StrictDG D.W D.d X.W X.d)
      (g : StrictDG X.W X.d Y.W Y.d) (w : List A),
      (adj Y (l.thenMap g)).val (word w) = g.alg ((adj X l).val (word w)))
    (unitQuasi : ∀ q, Function.Bijective
      (classes (adj D (StrictDG.ident D.W D.d)).property m q)) :
    HasEnvelope M m := by
  let η := adj D (StrictDG.ident D.W D.d)
  have onWords {Y : Type u} [AddCommGroup Y] [Module k Y]
      {p q : Words k A →ₗ[k] Y} (h : ∀ w : List A, p (word w) = q (word w)) :
      p = q := by
    apply Finsupp.lhom_ext
    intro j r
    have hs : (MonoidAlgebra.single j r : Words k A) = r • word (FreeMonoid.toList j) := by
      unfold word
      have he : FreeMonoid.ofList (FreeMonoid.toList j) = j := rfl
      rw [he, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    change p (MonoidAlgebra.single j r) = q (MonoidAlgebra.single j r)
    rw [hs, map_smul, map_smul, h]
  have postId (Y : AlgebraDG k) (g : StrictDG D.W D.d Y.W Y.d) :
      (adj Y g).val = g.alg.toLinearMap.comp η.val := by
    apply onWords
    intro w
    have h := post D Y (StrictDG.ident D.W D.d) g w
    have ex : (StrictDG.ident D.W D.d).thenMap g = g := StrictDG.ext (fun _ => rfl)
    rw [ex] at h
    exact h
  refine ⟨⟨D, η.val, η.property, unitQuasi, ?_⟩⟩
  intro Y instR instA V e laws τ hτ
  let T : AlgebraDG k := { T := Y, ring := instR, alg := instA, W := V, d := e, valid := laws }
  let pt : {v : Words k A →ₗ[k] T.T // Taylor M T.W T.d v} := ⟨τ, hτ⟩
  let f := (adj T).symm pt
  have hval : (adj T f).val = τ := congrArg Subtype.val ((adj T).apply_symm_apply pt)
  refine ⟨f, (postId T f).symm.trans hval, ?_⟩
  intro g hg
  apply (adj T).injective
  exact Subtype.ext ((postId T g).trans (hg.trans hval.symm))

end HigherReconstruction.HHPrimitive.COS
end

#print axioms HigherReconstruction.HHPrimitive.COS.hasEnvelope_of_oneObjectAdjunction
