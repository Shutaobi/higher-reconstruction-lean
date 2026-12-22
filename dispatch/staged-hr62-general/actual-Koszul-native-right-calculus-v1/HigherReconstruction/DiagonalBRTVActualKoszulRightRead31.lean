import HigherReconstruction.DiagonalBRTVActualKoszulRightCalculus31

/-! The source-fraction equality test applied to the same original
q31: two genuine finite strict maps agree exactly after an actual
quasi denominator and one genuine signed negative K homotopy. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian CategoryTheory
universe u
variable {k I : Type u} [Field k] (F : P k I)

theorem nativeKoszulHomotopyToDerived_isLocalization31 :
    (nativeKoszulHomotopyToDerived31 F).IsLocalization (nativeKoszulHomotopyQuasi31 F) :=
  Functor.IsLocalization.of_equivalence_target (nativeKoszulHomotopyQ31 F)
    (nativeKoszulHomotopyQuasi31 F) (nativeKoszulHomotopyToDerived31 F)
    (nativeKoszulHomotopyDerivedEquiv31 F).symm
    (eqToIso (nativeKoszulHomotopyDerivedToDerived_fac31 F))

theorem nativeKoszul_q31_map_eq_iff_preHomotopy31 {A B : KoszulBounded31 F} (f g : A ⟶ B) :
    (q31 F).map f = (q31 F).map g ↔
      ∃ (U : KoszulBounded31 F) (t : U ⟶ A), quasi31 F t ∧
        nativeKoszulHomotopyRel31 F (t ≫ f) (t ≫ g) := by
  letI := nativeKoszulHomotopyToDerived_isLocalization31 F
  constructor
  · intro h
    have h' : (nativeKoszulHomotopyToDerived31 F).map ((nativeKoszulHomotopyProjection31 F).map f) =
        (nativeKoszulHomotopyToDerived31 F).map ((nativeKoszulHomotopyProjection31 F).map g) := by
      rw [nativeKoszulHomotopyToDerived_map31,nativeKoszulHomotopyToDerived_map31,h]
    obtain ⟨⟨U⟩,t,ht,he⟩ := (MorphismProperty.map_eq_iff_precomp
      (nativeKoszulHomotopyToDerived31 F) (nativeKoszulHomotopyQuasi31 F)
      ((nativeKoszulHomotopyProjection31 F).map f)
      ((nativeKoszulHomotopyProjection31 F).map g)).mp h'
    obtain ⟨t₀,rfl⟩ := (nativeKoszulHomotopyProjection31 F).map_surjective t
    rw [← Functor.map_comp,← Functor.map_comp] at he
    exact ⟨U,t₀,(nativeKoszulHomotopyQuasi_map_iff31 F t₀).mp ht,
      (nativeKoszulHomotopy_eq_iff31 (t₀ ≫ f) (t₀ ≫ g)).mp he⟩
  · rintro ⟨U,t,ht,h⟩
    letI : IsIso ((q31 F).map t) := q31_inverts (F:=F) t ht
    apply (cancel_epi ((q31 F).map t)).mp
    rw [← Functor.map_comp,← Functor.map_comp]
    exact nativeKoszul_q31_respects_homotopy31 F h

#print axioms nativeKoszulHomotopyToDerived_isLocalization31
#print axioms nativeKoszul_q31_map_eq_iff_preHomotopy31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
