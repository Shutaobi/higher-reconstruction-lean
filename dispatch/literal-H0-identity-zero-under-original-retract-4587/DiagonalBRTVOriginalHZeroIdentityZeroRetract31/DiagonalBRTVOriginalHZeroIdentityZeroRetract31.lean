import HigherReconstruction.DiagonalBRTVOriginalHZeroIdentityZeroTransport31

/-! An actual retract of an identity-zero object is identity-zero in
the same original Table H⁰, using its own two zero product laws. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)

theorem originalHZero_literal_identZero_retract31 {A B : OriginalHZeroObj31 L}
    (i : A ⟶ B) (p : B ⟶ A) (h : i ≫ p = 𝟙 A) (hz : L.ident B.val = 0) :
    L.ident A.val = 0 := by
  let u : L.Hom A.val B.val 0 := i
  let v : L.Hom B.val A.val 0 := p
  have hu : u = 0 := by
    calc
      _ = L.comp (zero_add (0:ℤ)) (L.ident B.val) u := (Category.comp_id i).symm
      _ = _ := by
        rw [hz]
        exact originalHZero_literal_zero_comp31 L u
  change L.comp (zero_add (0:ℤ)) v u = L.ident A.val at h
  refine h.symm.trans ?_
  rw [hu]
  exact originalHZero_literal_comp_zero31 L v

#print axioms originalHZero_literal_identZero_retract31
end HigherReconstruction.PointRecovery.Morita.Table
end
