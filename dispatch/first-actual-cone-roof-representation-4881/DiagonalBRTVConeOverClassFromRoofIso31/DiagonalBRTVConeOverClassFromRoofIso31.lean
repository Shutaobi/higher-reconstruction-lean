import HigherReconstruction.DiagonalBRTVConeOverClassPrecomposeIso31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! A roof with invertible denominator has exactly the original
numerator's represented cone object. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {T A B Z : S}

theorem coneOverClass_of_roofIso31 (s : L.Hom T A 0) (g : L.Hom T B 0) (f : L.Hom A B 0)
    (e : L.comp (zero_add (0:ℤ)) f s = g)
    (h : IsIso (show (⟨T⟩ : OriginalHZeroObj31 L) ⟶ ⟨A⟩ from s))
    (hc : L.ConeOverClass31 g Z) : L.ConeOverClass31 f Z := by
  let s' : (⟨T⟩ : OriginalHZeroObj31 L) ⟶ ⟨A⟩ := s
  let f' : (⟨A⟩ : OriginalHZeroObj31 L) ⟶ ⟨B⟩ := f
  let g' : (⟨T⟩ : OriginalHZeroObj31 L) ⟶ ⟨B⟩ := g
  letI : IsIso s' := h
  let t : L.Hom A T 0 := inv s'
  have ht : L.Invertible t := (originalHZero_isIso_iff31 L t).mp (inferInstanceAs (IsIso (inv s')))
  have ex : L.comp (zero_add (0:ℤ)) g t = f := by
    change inv s' ≫ g' = f'
    have he : s' ≫ f' = g' := e
    rw [← he,← Category.assoc,IsIso.inv_hom_id,Category.id_comp]
  exact ex ▸ coneOverClass_precompose_invertible31 g t hc ht

#print axioms coneOverClass_of_roofIso31
end HigherReconstruction.PointRecovery.Morita.Table
end
