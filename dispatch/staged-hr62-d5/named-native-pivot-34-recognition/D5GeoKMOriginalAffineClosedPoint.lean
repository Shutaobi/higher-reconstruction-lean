import Mathlib.Algebra.Field.Basic

/-! An injective extension of test rings gives uniqueness and existence
of an affine closed-chart lift once the ambient lift and the generic
point are in the same chart. The proof uses the *actual* surjective q,
not flatness, reducedness, or recomputation of the graph ideal. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalAffineClosedPoint

universe u v w t
variable {P : Type u} {Q : Type v} {R : Type w} {F : Type t}
variable [CommRing P] [CommRing Q] [CommRing R] [CommRing F]

theorem affineClosedPoint_existsUnique (q : P →+* Q) (surj : Function.Surjective q)
    (ι : R →+* F) (inj : Function.Injective ι) (ambientRead : P →+* R)
    (genericRead : Q →+* F) (h : ι.comp ambientRead = genericRead.comp q) :
    ∃! f : Q →+* R, f.comp q = ambientRead ∧ ι.comp f = genericRead := by
  let pick : Q → P := fun a => Classical.choose (surj a)
  have hp (a : Q) : q (pick a) = a := Classical.choose_spec (surj a)
  let g : Q → R := fun a => ambientRead (pick a)
  have hg (a : Q) : ι (g a) = genericRead a :=
    (DFunLike.congr_fun h (pick a)).trans (congrArg genericRead (hp a))
  let f : Q →+* R :=
    { toFun := g
      map_one' := inj ((hg 1).trans ((map_one _).trans (map_one _).symm))
      map_zero' := inj ((hg 0).trans ((map_zero _).trans (map_zero _).symm))
      map_mul' := fun a b => inj (calc
        ι (g (a * b)) = genericRead (a * b) := hg _
        _ = genericRead a * genericRead b := map_mul _ _ _
        _ = ι (g a) * ι (g b) := congrArg₂ (· * ·) (hg a).symm (hg b).symm
        _ = ι (g a * g b) := (map_mul _ _ _).symm)
      map_add' := fun a b => inj (calc
        ι (g (a + b)) = genericRead (a + b) := hg _
        _ = genericRead a + genericRead b := map_add _ _ _
        _ = ι (g a) + ι (g b) := congrArg₂ (· + ·) (hg a).symm (hg b).symm
        _ = ι (g a + g b) := (map_add _ _ _).symm) }
  have hf : ι.comp f = genericRead := RingHom.ext hg
  refine ⟨f, ⟨?_, hf⟩, ?_⟩
  · apply RingHom.ext
    intro a
    apply inj
    change ι (g (q a)) = ι (ambientRead a)
    exact (hg (q a)).trans (DFunLike.congr_fun h a).symm
  · intro f' hf'
    apply RingHom.ext
    intro a
    apply inj
    exact (DFunLike.congr_fun hf'.2 a).trans (DFunLike.congr_fun hf a).symm

#print axioms affineClosedPoint_existsUnique
end HigherReconstruction.D5Contact.HROriginalAffineClosedPoint
