import HigherReconstruction.DiagonalBRTVLiteralSuspendFactor31

/-! The identity on the unchanged index set is precisely homogeneous
of degree +1 out of the original signed suspension and degree −1
into it. Only this parity membership is proved here; no existence of
a cohomological Shift and no map on Cokers is inferred from membership. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q : Factor A f)

open scoped Classical in
theorem literalSuspendIdentityToEntries21 :
    (1 : Matrix Q.size.idx Q.size.idx A) ∈
      (literalSuspendFactor31 Q).size.entries Q.size A 1 := by
  apply ((literalSuspendFactor31 Q).size.parity Q.size A _ 1).mpr
  intro a b hab
  have hne : a ≠ b := by
    intro h
    subst b
    change (1+Q.size.w a)%2 ≠ (Q.size.w a+1)%2 at hab
    omega
  rw [Matrix.one_apply,if_neg hne]

open scoped Classical in
theorem literalSuspendIdentityFromEntries21 :
    (1 : Matrix Q.size.idx Q.size.idx A) ∈
      Q.size.entries (literalSuspendFactor31 Q).size A (-1) := by
  apply (Q.size.parity (literalSuspendFactor31 Q).size A _ (-1)).mpr
  intro a b hab
  have hne : a ≠ b := by
    intro h
    subst b
    change ((-1:ℤ)+(Q.size.w a+1))%2 ≠ (Q.size.w a)%2 at hab
    omega
  rw [Matrix.one_apply,if_neg hne]

#print axioms literalSuspendIdentityToEntries21
#print axioms literalSuspendIdentityFromEntries21
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
