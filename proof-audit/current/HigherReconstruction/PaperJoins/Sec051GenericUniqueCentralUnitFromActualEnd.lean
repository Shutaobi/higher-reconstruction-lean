import HigherReconstruction.PaperJoins.Sec051OriginalMCMCechCentralizerTransport

/- Unique central unit using the already computed genuine bimodule End
algebra. This is independent of W, P, charts, or any geometric coefficient
construction. The scalar action is exactly the inverse of that End/centre
identification. There is no fresh calibration. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
universe u

section LabelTransport
variable {k A V D : Type u} [Field k] [AddCommGroup V] [Module k V]
variable [Ring D] [Algebra k D]
variable (L T : A → Module.End k V)

-- The subalgebra and subring centres have the identical elements.
def centreSubalgebraToSubring51 : Subalgebra.center k D ≃* Subring.center D where
  toFun c := ⟨c.val,c.property⟩
  invFun c := ⟨c.val,c.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable (I : bothEnd51 k L T ≃ₐ[k] Subalgebra.center k D)

def nativeEndLabelEquiv51 : bothEnd51 k L T ≃* Subring.center D :=
  I.toRingEquiv.toMulEquiv.trans (centreSubalgebraToSubring51 (k:=k) (D:=D))

def nativeEndScalarFromCentre51 (c : Subring.center D) : Module.End k V :=
  ((nativeEndLabelEquiv51 L T I).symm c).val

-- Units in the actual End algebra correspond to exactly one central
-- unit inducing that endomorphism at EVERY point of the full dual.
theorem nativeEndCentralUnitLabel51 (u : (bothEnd51 k L T)ˣ) :
    ∃! c : (Subring.center D)ˣ, ∀ w : V,
      nativeEndScalarFromCentre51 L T I (c : Subring.center D) w =
        (u.val.val : Module.End k V) w := by
  let e := nativeEndLabelEquiv51 L T I
  let c := Units.map e.toMonoidHom u
  have hc : e.symm (c : Subring.center D) = (u : bothEnd51 k L T) :=
    e.symm_apply_apply _
  refine ⟨c,?_,?_⟩
  · intro w
    exact congrArg (fun f : bothEnd51 k L T => f.val w) hc
  · intro d hd
    apply Units.ext
    apply e.symm.injective
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    exact (hd w).trans (congrArg (fun f : bothEnd51 k L T => f.val w) hc).symm
end LabelTransport

section CompatibleAutomorphisms
variable {k A V : Type u} [Field k] [AddCommGroup V] [Module k V]
variable (L T : A → Module.End k V)
variable (q : V ≃ₗ[k] V)
variable (ql : ∀ a w, q (L a w) = L a (q w))
variable (qr : ∀ a w, q (T a w) = T a (q w))

-- Every compatible automorphism is a genuine unit of the actual
-- centralizer, not merely an invertible vector-space endomorphism.
def nativeEndCompatibleAutUnit51 : (bothEnd51 k L T)ˣ := by
  let u : bothEnd51 k L T := ⟨q.toLinearMap,(memBoth51 L T _).mpr ⟨ql,qr⟩⟩
  have qsl (a : A) (w : V) : q.symm (L a w) = L a (q.symm w) := by
    apply q.injective
    calc
      _ = L a w := q.apply_symm_apply _
      _ = L a (q (q.symm w)) := congrArg (L a) (q.apply_symm_apply w).symm
      _ = _ := (ql a (q.symm w)).symm
  have qsr (a : A) (w : V) : q.symm (T a w) = T a (q.symm w) := by
    apply q.injective
    calc
      _ = T a w := q.apply_symm_apply _
      _ = T a (q (q.symm w)) := congrArg (T a) (q.apply_symm_apply w).symm
      _ = _ := (qr a (q.symm w)).symm
  let v : bothEnd51 k L T := ⟨q.symm.toLinearMap,(memBoth51 L T _).mpr ⟨qsl,qsr⟩⟩
  refine ⟨u,v,?_,?_⟩
  · apply Subtype.ext
    apply LinearMap.ext
    intro w
    change q (q.symm w) = w
    exact q.apply_symm_apply w
  · apply Subtype.ext
    apply LinearMap.ext
    intro w
    change q.symm (q w) = w
    exact q.symm_apply_apply w

variable {D : Type u} [Ring D] [Algebra k D]
variable (I : bothEnd51 k L T ≃ₐ[k] Subalgebra.center k D)
include ql qr in
theorem nativeEndCompatibleAutomorphismNormalization51 :
    ∃! c : (Subring.center D)ˣ, ∀ w : V,
      nativeEndScalarFromCentre51 L T I (c : Subring.center D) w = q w :=
  nativeEndCentralUnitLabel51 L T I (nativeEndCompatibleAutUnit51 L T q ql qr)
end CompatibleAutomorphisms

section RelativeEquivalences
variable {k A H V D : Type u} [Field k] [AddCommGroup H] [Module k H]
variable [AddCommGroup V] [Module k V] [Ring D] [Algebra k D]
variable (L T : A → Module.End k V)
variable (I : bothEnd51 k L T ≃ₐ[k] Subalgebra.center k D)
variable (ml : A → H → H) (mr : H → A → H)
variable (E E' : H ≃ₗ[k] V)
variable (l0 : ∀ a x, E (ml a x) = L a (E x))
variable (r0 : ∀ x a, E (mr x a) = T a (E x))
variable (l1 : ∀ a x, E' (ml a x) = L a (E' x))
variable (r1 : ∀ x a, E' (mr x a) = T a (E' x))

-- The exact relative statement: any two compatible equivalences differ
-- by a unique centre unit acting through the actual End identification.
-- It is valid even at zero, since the identified centre is then zero.
include l0 r0 l1 r1 in
theorem nativeEndRelativeCentralUnitNormalization51 :
    ∃! c : (Subring.center D)ˣ, ∀ x : H,
      E' x = nativeEndScalarFromCentre51 L T I (c : Subring.center D) (E x) := by
  let q := E.symm.trans E'
  have ql (a : A) (w : V) : q (L a w) = L a (q w) := by
    obtain ⟨x,rfl⟩ := E.surjective w
    change E' (E.symm (L a (E x))) = L a (E' (E.symm (E x)))
    rw [←l0 a x]
    simpa only [LinearEquiv.symm_apply_apply] using l1 a x
  have qr (a : A) (w : V) : q (T a w) = T a (q w) := by
    obtain ⟨x,rfl⟩ := E.surjective w
    change E' (E.symm (T a (E x))) = T a (E' (E.symm (E x)))
    rw [←r0 x a]
    simpa only [LinearEquiv.symm_apply_apply] using r1 x a
  obtain ⟨c,hc,hu⟩ := nativeEndCompatibleAutomorphismNormalization51 L T q ql qr I
  have eq (x : H) : q (E x) = E' x := by
    change E' (E.symm (E x)) = _
    rw [E.symm_apply_apply]
  refine ⟨c,fun x => (eq x).symm.trans (hc (E x)).symm,?_⟩
  intro d hd
  apply hu d
  intro w
  obtain ⟨x,rfl⟩ := E.surjective w
  exact (hd x).symm.trans (eq x).symm
end RelativeEquivalences

section NativeUniversalLaw
variable {k A V D : Type u} [Field k] [AddCommGroup V] [Module k V] [Ring D] [Algebra k D]
variable (L T : A → Module.End k V)
variable (I : bothEnd51 k L T ≃ₐ[k] Subalgebra.center k D)

-- A native End-law on its own V, with no original word/model telescope.
-- In particular one may take H to be the original odd cohomology.
def NativeEndRelativeNormalizationLaw51 : Prop :=
  ∀ (H : Type u) [AddCommGroup H] [Module k H]
    (ml : A → H → H) (mr : H → A → H) (E E' : H ≃ₗ[k] V),
    (∀ a x, E (ml a x) = L a (E x)) →
    (∀ x a, E (mr x a) = T a (E x)) →
    (∀ a x, E' (ml a x) = L a (E' x)) →
    (∀ x a, E' (mr x a) = T a (E' x)) →
    ∃! c : (Subring.center D)ˣ, ∀ x,
      E' x = nativeEndScalarFromCentre51 L T I (c : Subring.center D) (E x)

theorem nativeEndRelativeNormalizationLaw51 : NativeEndRelativeNormalizationLaw51 L T I := by
  intro H iH mH ml mr E E' l0 r0 l1 r1
  exact nativeEndRelativeCentralUnitNormalization51 L T I ml mr E E' l0 r0 l1 r1
end NativeUniversalLaw

#print axioms nativeEndCentralUnitLabel51
#print axioms nativeEndCompatibleAutUnit51
#print axioms nativeEndCompatibleAutomorphismNormalization51
#print axioms nativeEndRelativeCentralUnitNormalization51
#print axioms nativeEndRelativeNormalizationLaw51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
