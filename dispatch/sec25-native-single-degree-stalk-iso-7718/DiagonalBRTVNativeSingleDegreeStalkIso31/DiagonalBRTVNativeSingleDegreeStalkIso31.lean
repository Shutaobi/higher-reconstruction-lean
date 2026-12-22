import HigherReconstruction.DiagonalBRTVStalkFreeBoundResolution31
import HigherReconstruction.DiagonalBRTVNativeBoundedShift31

/-! A native bounded object actually concentrated in one integer degree
is strictly chain-isomorphic to the shifted stalk of that very term.
The two maps are the original degree cast at the unique slot and the
unique zero maps elsewhere. No cohomological collapse is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower SYStalk.StalkBounded
universe u
variable {R : Type u} [CommRing R]

def actualNativeSingleDegreeCoh31 (B : BoundedCoh R) (t : ℤ) : Coh R where
  M := B.cochain.X t
  finite := B.finiteTerm t

private theorem actualNativeSingleDegreeStalk_outside31 (B : BoundedCoh R) (t i : ℤ)
    (hi : i ≠ t) :
    Subsingleton ((nativeShift31 (object (actualNativeSingleDegreeCoh31 B t)) (-t)).cochain.X i) :=
  SYStalk.StalkComplex.nonzero_degree_trivial (actualNativeSingleDegreeCoh31 B t)
    (i + (-t)) (by omega)

private def actualNativeSingleDegreeCast31 (E : BoundedCoh R) {i j : ℤ} (h : i = j) :
    E.cochain.X i ≃ₗ[R] E.cochain.X j := by
  subst j
  exact LinearEquiv.refl R _

private def actualNativeSingleDegreeGradeIso31 (B : BoundedCoh R) (t : ℤ)
    (hB : ∀ i : ℤ, i ≠ t → Subsingleton (B.cochain.X i)) (i : ℤ) :
    B.cochain.X i ≃ₗ[R]
      (nativeShift31 (object (actualNativeSingleDegreeCoh31 B t)) (-t)).cochain.X i := by
  by_cases h : i = t
  · subst i
    exact actualNativeSingleDegreeCast31 (object (actualNativeSingleDegreeCoh31 B t))
      (add_neg_cancel t).symm
  · letI := hB i h
    letI := actualNativeSingleDegreeStalk_outside31 B t i h
    exact {
      toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_add' := by intro _ _; simp only [zero_add]
      map_smul' := by intro _ _; simp only [smul_zero] }

private def actualNativeSingleDegreeChain31 {X Y : BoundedCoh R} (t : ℤ)
    (hX : ∀ i : ℤ, i ≠ t → Subsingleton (X.cochain.X i))
    (hY : ∀ i : ℤ, i ≠ t → Subsingleton (Y.cochain.X i))
    (f : ∀ i, X.cochain.X i →ₗ[R] Y.cochain.X i) : X ⟶ Y :=
  (show Chain X.cochain Y.cochain from {
    app := f
    comm i x := by
      by_cases h : i = t
      · subst i
        letI : Subsingleton (Y.cochain.X (t+1)) := hY _ (by omega)
        exact Subsingleton.elim _ _
      · letI : Subsingleton (X.cochain.X i) := hX i h
        have hx : x = 0 := Subsingleton.elim _ _
        simp only [hx, map_zero] })

private theorem actualNativeSingleDegreeChain_ext31 {X Y : Cochain.{u,u} R}
    {p q : Chain X Y} (h : ∀ i x, p.app i x = q.app i x) : p = q := by
  have e : p.app = q.app := funext (fun i => LinearMap.ext (h i))
  cases p
  cases q
  cases e
  rfl

def actualNativeSingleDegreeStalkIso31 (B : BoundedCoh R) (t : ℤ)
    (hB : ∀ i : ℤ, i ≠ t → Subsingleton (B.cochain.X i)) :
    B ≅ nativeShift31 (object (actualNativeSingleDegreeCoh31 B t)) (-t) where
  hom := actualNativeSingleDegreeChain31 t hB (actualNativeSingleDegreeStalk_outside31 B t)
    (fun i => (actualNativeSingleDegreeGradeIso31 B t hB i).toLinearMap)
  inv := actualNativeSingleDegreeChain31 t (actualNativeSingleDegreeStalk_outside31 B t) hB
    (fun i => (actualNativeSingleDegreeGradeIso31 B t hB i).symm.toLinearMap)
  hom_inv_id := by
    apply actualNativeSingleDegreeChain_ext31
    intro i x
    exact (actualNativeSingleDegreeGradeIso31 B t hB i).symm_apply_apply x
  inv_hom_id := by
    apply actualNativeSingleDegreeChain_ext31
    intro i x
    exact (actualNativeSingleDegreeGradeIso31 B t hB i).apply_symm_apply x

#print axioms actualNativeSingleDegreeCoh31
#print axioms actualNativeSingleDegreeStalkIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
