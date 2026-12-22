import HigherReconstruction.DiagonalBRTVEntryFormula

/-! The BRTV right-order displayed differential and the frozen left
literal differential on the identical homogeneous row. This is a
differential convention check only; changing composition requires
the accompanying Koszul convention as well. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v

/-- (-1)^(n(n+1)/2), written by residues to avoid choosing a rational
expression in the exponent. -/
def brtvRightToLeftSign31 {M : Type*} [AddCommGroup M] (n : ℤ) (x : M) : M :=
  if n%4=0 ∨ n%4=3 then x else -x

theorem brtvRightToLeft_diff31 {M : Type*} [AddCommGroup M] (n : ℤ) (x y : M) :
    brtvRightToLeftSign31 (n+1) (x-twist n y) =
      brtvRightToLeftSign31 n y-twist n (brtvRightToLeftSign31 n x) := by
  have hn : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases hn with h|h|h|h
  · have hp : n%2=0 := by omega
    have hq : (n+1)%4=1 := by omega
    simpa [brtvRightToLeftSign31,twist,h,hp,hq] using (neg_sub x y)
  · have hp : n%2≠0 := by omega
    have hq : (n+1)%4=2 := by omega
    have hxy : -(x+y) = -y-x := by rw [neg_add_rev,sub_eq_add_neg]
    simpa [brtvRightToLeftSign31,twist,h,hp,hq,sub_neg_eq_add] using hxy
  · have hp : n%2=0 := by omega
    have hq : (n+1)%4=3 := by omega
    simpa [brtvRightToLeftSign31,twist,h,hp,hq,sub_eq_add_neg] using (add_comm x (-y))
  · have hp : n%2≠0 := by omega
    have hq : (n+1)%4=0 := by omega
    simpa [brtvRightToLeftSign31,twist,h,hp,hq,sub_neg_eq_add] using (add_comm x y)

variable {k : Type u} [Field k] {A : Type v} [CommRing A]
variable (φ : k →+* A) {f : A} {Q T : Z2.Label f} {n : ℤ}

theorem literalBRTVRightSign_raw31 (x : ((Z2.literal φ f).dg.hom Q T).X n) :
    Z2.raw φ (brtvRightToLeftSign31 n x) = brtvRightToLeftSign31 n (Z2.raw φ x) := by
  unfold brtvRightToLeftSign31
  split <;> rfl

theorem literalBRTVRightSign_d31 (x : ((Z2.literal φ f).dg.hom Q T).X n) :
    Z2.raw φ (((Z2.literal φ f).dg.hom Q T).d n (brtvRightToLeftSign31 n x)) =
      brtvRightToLeftSign31 (n+1) (Z2.raw φ x * Q.down.D - twist n (T.down.D * Z2.raw φ x)) := by
  rw [Z2.entry_d,literalBRTVRightSign_raw31]
  have hl : T.down.D * brtvRightToLeftSign31 n (Z2.raw φ x) =
      brtvRightToLeftSign31 n (T.down.D * Z2.raw φ x) := by
    unfold brtvRightToLeftSign31
    split
    · rfl
    · exact Matrix.mul_neg _ _
  have hr : brtvRightToLeftSign31 n (Z2.raw φ x) * Q.down.D =
      brtvRightToLeftSign31 n (Z2.raw φ x * Q.down.D) := by
    unfold brtvRightToLeftSign31
    split
    · rfl
    · exact Matrix.neg_mul _ _
  rw [hl,hr]
  exact (brtvRightToLeft_diff31 n (Z2.raw φ x * Q.down.D) (T.down.D * Z2.raw φ x)).symm

#print axioms brtvRightToLeft_diff31
#print axioms literalBRTVRightSign_raw31
#print axioms literalBRTVRightSign_d31
end HigherReconstruction.PointRecovery.Morita.Z2
end
