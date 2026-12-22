import HigherReconstruction.D5GeoCompletedChartFaces
import HigherReconstruction.D5GeoCompletedChartTransport

/-! Reassemble the literal signed ordered complex on the newly
extended projective modules. The map on an individual face acts on
the restricted vectors by the actual bundle action. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open Cech Module
open scoped BigOperators TensorProduct
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
variable {U : Type u} [CommRing U] (Z : Type u) [CommRing Z] [Algebra U Z]
  {m : ℕ}

theorem used {n : ℕ} (s : Intersection m n) : s.val.Nonempty :=
  Finset.card_pos.mp (by rw [s.property]; exact Nat.succ_pos n)

section
variable {E F : Finset (Fin m) → Type u}
  [∀ s, Ring (E s)] [∀ s, Algebra U (E s)] [∀ s, Ring (F s)]
  (e : ∀ s : Finset (Fin m), s.Nonempty → Z ⊗[U] E s ≃+* F s)
  (ρ : StrictRestrictions (B:=U) (E:=E))

def repack (n : ℕ) : Z ⊗[U] Slots E n ≃+* Slots F n :=
  (presentAlg (U:=U) (E:=E) Z n).toRingEquiv.trans
    (RingEquiv.piCongrRight (fun s : Intersection m n => e s.val (used s)))

theorem repack_at (n : ℕ) (x : Z ⊗[U] Slots E n) (s : Intersection m n) :
    repack Z e n x s = e s.val (used s) (present (U:=U) (E:=E) Z n x s) := rfl

def faceOperator {n : ℕ} (s : Intersection m (n+1)) (i : Face s.val) :
    F (face s i).val →+ F s.val :=
  (e s.val (used s)).toAddEquiv.toAddMonoidHom.comp
    (((ρ.edges s.val i).baseChange Z).toAddMonoidHom.comp
      (e (face s i).val (used (face s i))).symm.toAddEquiv.toAddMonoidHom)

theorem faceOperator_apply {n : ℕ} (s : Intersection m (n+1)) (i : Face s.val)
    (x : Z ⊗[U] E (face s i).val) :
    faceOperator Z e ρ s i (e (face s i).val (used (face s i)) x) =
      e s.val (used s) ((ρ.edges s.val i).baseChange Z x) := by
  change e s.val _ ((ρ.edges s.val i).baseChange Z
    ((e (face s i).val _).symm (e (face s i).val _ x))) = _
  rw [RingEquiv.symm_apply_apply]

theorem repack_delta (n : ℕ) (x : Z ⊗[U] Slots E n) (s : Intersection m (n+1)) :
    repack Z e (n+1) ((Cech.delta ρ.edges n).baseChange Z x) s =
      ∑ i : Face s.val, Cech.sign s.val i.val •
        faceOperator Z e ρ s i (repack Z e n x (face s i)) := by
  rw [repack_at,present_delta,delta_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,repack_at,faceOperator_apply]
  rfl
end

section
variable (T F : Finset (Fin m) → Type u)
  [∀ s, CommRing (T s)] [∀ s, Algebra U (T s)]
  [∀ s, AddCommGroup (F s)] [∀ s, Module (T s) (F s)]
  [∀ s, Module U (F s)] [∀ s, IsScalarTower U (T s) (F s)]
  (fin : ∀ s : Finset (Fin m), s.Nonempty → Module.Finite (T s) (F s))
  (proj : ∀ s : Finset (Fin m), s.Nonempty → Module.Projective (T s) (F s))

abbrev pulled (s : Finset (Fin m)) := (T s ⊗[U] Z) ⊗[T s] F s
abbrev pulledEnd (s : Finset (Fin m)) :=
  End (T s ⊗[U] Z) ((T s ⊗[U] Z) ⊗[T s] F s)

def localEnds
    (fin : ∀ s : Finset (Fin m), s.Nonempty → Module.Finite (T s) (F s))
    (proj : ∀ s : Finset (Fin m), s.Nonempty → Module.Projective (T s) (F s))
    (s : Finset (Fin m)) (hs : s.Nonempty) :
    Z ⊗[U] End (T s) (F s) ≃+* pulledEnd (U:=U) Z T F s :=
  letI := fin s hs
  letI := proj s hs
  chartEnd (B:=U) Z (T s) (F s)

theorem localEnds_original (s : Finset (Fin m)) (hs : s.Nonempty)
    (g : End (T s) (F s)) (a : T s ⊗[U] Z) (v : F s) :
    localEnds (U:=U) Z T F fin proj s hs ((1:Z) ⊗ₜ[U] g) (a ⊗ₜ[T s] v) = a ⊗ₜ[T s] g v :=
  letI := fin s hs
  letI := proj s hs
  chartEnd_original_apply (B:=U) Z (T s) (F s) g a v

variable (ρ : StrictRestrictions (B:=U) (E:=fun s => End (T s) (F s)))

theorem faceOperator_action {n : ℕ} (s : Intersection m (n+1)) (i : Face s.val)
    (g : F (face s i).val →ₗ[U] F s.val)
    (compat : ∀ f : End (T (face s i).val) (F (face s i).val), ∀ v, g (f v) = ρ.edges s.val i f (g v))
    (f : pulledEnd (U:=U) Z T F (face s i).val) (v : pulled (U:=U) Z T F (face s i).val) :
    pullRestriction (B:=U) Z (T (face s i).val) (T s.val) g (f v) =
      faceOperator Z (localEnds (U:=U) Z T F fin proj) ρ s i f
        (pullRestriction (B:=U) Z (T (face s i).val) (T s.val) g v) := by
  obtain ⟨x,rfl⟩ := (localEnds (U:=U) Z T F fin proj (face s i).val (used (face s i))).surjective f
  rw [faceOperator_apply]
  letI := fin s.val (used s)
  letI := proj s.val (used s)
  letI := fin (face s i).val (used (face s i))
  letI := proj (face s i).val (used (face s i))
  exact pullRestriction_action (B:=U) Z (T (face s i).val) (T s.val) g (ρ.edges s.val i) compat x v
end

#print axioms repack_delta
#print axioms localEnds_original
#print axioms faceOperator_action
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
