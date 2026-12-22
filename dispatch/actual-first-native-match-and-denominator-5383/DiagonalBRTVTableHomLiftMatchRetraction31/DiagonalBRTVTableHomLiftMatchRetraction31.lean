import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31

/-! A lifted Match determines the exact degree-zero retraction in the
same original table. Carry out the linear-equivalence calculation with
an abstract table so the native Hom instances are never unfolded. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
universe u v w
variable {k : Type u} [Field k] {O : Type w}

theorem liftedMatchHZero_retract_elim31 (L : Table.{u,v,w} k O) {A B : O}
    (m : (liftTable L).Match A B) {P : Prop}
    (useRetract : ∀ (f : L.Hom A B 0) (g : L.Hom B A 0),
      L.comp (zero_add (0:ℤ)) g f = L.ident A → P) : P := by
  let f : L.Hom A B 0 := (liftHZeroEquiv31 L A B).symm (Table.degreeZero m.f)
  let g : L.Hom B A 0 := (liftHZeroEquiv31 L B A).symm (Table.degreeZero m.g)
  have hf : liftHZeroEquiv31 L A B f = Table.degreeZero m.f :=
    (liftHZeroEquiv31 L A B).apply_symm_apply _
  have hg : liftHZeroEquiv31 L B A g = Table.degreeZero m.g :=
    (liftHZeroEquiv31 L B A).apply_symm_apply _
  apply useRetract f g
  apply (liftHZeroEquiv31 L A A).injective
  calc
    liftHZeroEquiv31 L A A (L.comp (zero_add (0:ℤ)) g f) =
        (liftTable L).comp (zero_add (0:ℤ))
          (liftHZeroEquiv31 L B A g) (liftHZeroEquiv31 L A B f) :=
      liftHZeroEquiv31_comp L g f
    _ = (liftTable L).comp (zero_add (0:ℤ))
          (Table.degreeZero m.g) (Table.degreeZero m.f) := by rw [hg,hf]
    _ = (liftTable L).ident A := m.gf
    _ = liftHZeroEquiv31 L A A (L.ident A) := (liftHGrade_ident31 L A).symm

#print axioms liftedMatchHZero_retract_elim31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
