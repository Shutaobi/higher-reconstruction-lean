import HigherReconstruction.D5GeoCompletedChartRealized
import HigherReconstruction.D5GeoCompletedChartMixed
import Mathlib.Algebra.Algebra.Pi

/-! The actual ordered signs, with linearity for the structural
coefficient action. Unlike the generic augmentation, this conclusion
is on the product labelled by intersections. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open Cech
open scoped BigOperators TensorProduct
universe u
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 350000
variable {U : Type u} [CommRing U] (Z : Type u) [CommRing Z] [Algebra U Z]
  {m : ℕ} {E F : Finset (Fin m) → Type u}
  [∀ s, Ring (E s)] [∀ s, Algebra U (E s)] [∀ s, Ring (F s)] [∀ s, Algebra Z (F s)]
  (e : ∀ s : Finset (Fin m), s.Nonempty → Z ⊗[U] E s ≃ₐ[Z] F s)
  {Γ : Type u} [Ring Γ] [Algebra U Γ]
  (i : Γ →ₐ[U] Slots E 0) (ρ : StrictRestrictions (B:=U) (E:=E))

def decorated (n : ℕ) : Z ⊗[U] Slots E n ≃ₐ[Z] Slots F n :=
  (presentAlg (U:=U) (E:=E) Z n).trans
    (AlgEquiv.piCongrRight (fun s : Intersection m n => e s.val (used s)))

def changedFace {s t : Finset (Fin m)} (h : s ⊆ t) : F s →ₗ[Z] F t :=
  if hs : s.Nonempty then (e t (hs.mono h)).toLinearMap.comp
    (((scalarFaces Z ρ).restrict h).comp (e s hs).symm.toLinearMap)
  else 0

theorem changedFace_apply {s t : Finset (Fin m)} (h : s ⊆ t) (hs : s.Nonempty) (v : F s) :
    changedFace Z e ρ h v = e t (hs.mono h)
      ((scalarFaces Z ρ).restrict h ((e s hs).symm v)) := by
  rw [changedFace,dif_pos hs]
  rfl

def changed : StrictRestrictions (B:=Z) (E:=F) where
  restrict h := changedFace Z e ρ h
  trans {s t w} h j v := by
    by_cases hs : s.Nonempty
    · rw [changedFace_apply Z e ρ j (hs.mono h),changedFace_apply Z e ρ h hs,
        changedFace_apply Z e ρ (h.trans j) hs,AlgEquiv.symm_apply_apply,
        (scalarFaces Z ρ).trans]
    · simp only [changedFace,dif_neg hs,LinearMap.zero_apply,map_zero]

theorem decorated_delta (n : ℕ) (x : Z ⊗[U] Slots E n) :
    decorated Z e (n+1) ((Cech.delta ρ.edges n).baseChange Z x) =
      Cech.delta (changed Z e ρ).edges n (decorated Z e n x) := by
  funext s
  change e s.val (used s) (present Z (n+1) ((Cech.delta ρ.edges n).baseChange Z x) s) = _
  rw [present_delta,delta_apply,delta_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  apply congrArg (Cech.sign s.val j.val • ·)
  let h := Finset.erase_subset j.val s.val
  change e s.val _ ((scalarFaces Z ρ).restrict h (present Z n x (face s j))) =
    changedFace Z e ρ h (e (face s j).val _ (present Z n x (face s j)))
  rw [changedFace_apply Z e ρ h (used (face s j))]
  let k : Z ⊗[U] E (face s j).val ≃ₐ[Z] F (face s j).val :=
    e (face s j).val (used (face s j))
  change e s.val (used s) ((scalarFaces Z ρ).restrict h
    (present Z n x (face s j))) = e s.val (used s) ((scalarFaces Z ρ).restrict h
    (k.symm (k (present Z n x (face s j)))))
  rw [AlgEquiv.symm_apply_apply]

def decoratedAugmentation : Z ⊗[U] Γ →ₐ[Z] Slots F 0 :=
  (decorated Z e 0).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id Z Z) i)

theorem decoratedAugmentation_mark (v : Γ) (s : Intersection m 0) :
    decoratedAugmentation Z e i ((1:Z) ⊗ₜ[U] v) s =
      e s.val (used s) ((1:Z) ⊗ₜ[U] (i v s)) := rfl

def DecoratedExact : Prop :=
  Augmented (M:=fun n => Slots F (n+1))
    (decoratedAugmentation Z e i).toLinearMap (Cech.delta (changed Z e ρ).edges 0)
    (fun n => Cech.delta (changed Z e ρ).edges (n+1))

theorem decorated_exact
    (ac : Augmented (M:=fun n => Z ⊗[U] Slots E (n+1))
      (i.toLinearMap.baseChange Z)
      ((Cech.delta ρ.edges 0).baseChange Z)
      (fun n => (Cech.delta ρ.edges (n+1)).baseChange Z)) :
    DecoratedExact Z e i ρ := by
  unfold DecoratedExact
  refine across_augmented (M:=fun n => Z ⊗[U] Slots E (n+1))
    (N:=fun n => Slots F (n+1))
    (AddEquiv.refl _) (decorated Z e 0).toLinearEquiv.toAddEquiv
    (fun n => (decorated Z e (n+1)).toLinearEquiv.toAddEquiv) ac ?_ ?_ ?_
  · exact fun _ => rfl
  · exact decorated_delta Z e ρ 0
  · exact fun n => decorated_delta Z e ρ (n+1)

#print axioms changed
#print axioms decorated_delta
#print axioms decoratedAugmentation_mark
#print axioms decorated_exact
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
