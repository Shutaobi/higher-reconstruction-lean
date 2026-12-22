import HigherReconstruction.DiagonalBRTVSYStalkGenericCurry

/-!
# Recursive descent of the actual coface through the literal tensor stages

At each step the accepted normalized head slot is followed by the
previous real tensor lift. Pure-word readback determines the entire
linear map on the original stage. No comparison of models or assumed
linear map on a different carrier enters this construction.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericTensorDescend

open scoped TensorProduct

universe u v
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
variable (M : Coh R) (Y : Type v) [AddCommGroup Y] [Module k Y]

abbrev LocalGood (m : ℕ) := GenericCurry.good k R (stage k M 0 →ₗ[k] Y) m

/-- Represented raw words already detect maps out of the actual stage. -/
theorem ext_packed :
    ∀ (m : ℕ) (f g : stage k M m →ₗ[k] Y),
      (∀ (w : Fin m → R) (x : stage k M 0),
        f (GenericRaw.pack k M m w x) = g (GenericRaw.pack k M m w x)) → f = g := by
  intro m
  induction m with
  | zero =>
      intro f g h
      exact LinearMap.ext (fun x => h Fin.elim0 x)
  | succ m ih =>
      intro f g h
      refine TensorProduct.ext' (M:=Reduced k R) (N:=stage k M m) ?_
      intro a y
      obtain ⟨r, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective a
      have hcomp :
          f.comp (GenericRaw.insert k M m r) = g.comp (GenericRaw.insert k M m r) := by
        apply ih
        intro w x
        simpa only [GenericRaw.pack_cons, LinearMap.comp_apply] using h (Fin.cons r w) x
      exact congrArg (fun e : stage k M m →ₗ[k] Y => e y) hcomp

private structure LiftSpec (m : ℕ) where
  out : LocalGood k R M Y m →ₗ[k] (stage k M m →ₗ[k] Y)
  pure : ∀ (F : LocalGood k R M Y m) (w : Fin m → R) (x : stage k M 0),
    out F (GenericRaw.pack k M m w x) = F.val w x

private def atZero : LiftSpec k R M Y 0 where
  out :=
    { toFun := fun F => F.val Fin.elim0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  pure := by
    intro F w x
    have hw : w = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst w
    rfl

private def nextMap (m : ℕ) (S : LiftSpec k R M Y m) (F : LocalGood k R M Y (m + 1)) :
    stage k M (m + 1) →ₗ[k] Y :=
  TensorProduct.lift (S.out.comp (GenericCurry.quotientHead k R (stage k M 0 →ₗ[k] Y) m F))

private theorem next_pure (m : ℕ) (S : LiftSpec k R M Y m) (F : LocalGood k R M Y (m + 1))
    (w : Fin (m + 1) → R) (x : stage k M 0) :
    nextMap k R M Y m S F (GenericRaw.pack k M (m + 1) w x) = F.val w x := by
  refine Fin.consCases
    (P := fun v : Fin (m + 1) → R =>
      nextMap k R M Y m S F (GenericRaw.pack k M (m + 1) v x) = F.val v x)
    ?_ w
  intro r v
  rw [GenericRaw.pack_cons]
  change TensorProduct.lift (S.out.comp (GenericCurry.quotientHead k R (stage k M 0 →ₗ[k] Y) m F))
      (letter k r ⊗ₜ[k] GenericRaw.pack k M m v x) = _
  rw [TensorProduct.lift.tmul, LinearMap.comp_apply, GenericCurry.quotientHead_letter,
    S.pure, GenericCurry.curry_apply]

private def nextSpec (m : ℕ) (S : LiftSpec k R M Y m) : LiftSpec k R M Y (m + 1) where
  out :=
    { toFun := nextMap k R M Y m S
      map_add' := by
        intro F G
        apply ext_packed k R M Y (m + 1)
        intro w x
        change nextMap k R M Y m S (F + G) (GenericRaw.pack k M (m + 1) w x) =
          (nextMap k R M Y m S F + nextMap k R M Y m S G) (GenericRaw.pack k M (m + 1) w x)
        have h : (F + G).val w x = F.val w x + G.val w x := rfl
        simpa only [LinearMap.add_apply, next_pure] using h
      map_smul' := by
        intro c F
        apply ext_packed k R M Y (m + 1)
        intro w x
        change nextMap k R M Y m S (c • F) (GenericRaw.pack k M (m + 1) w x) =
          (c • nextMap k R M Y m S F) (GenericRaw.pack k M (m + 1) w x)
        have h : (c • F).val w x = c • F.val w x := rfl
        simpa only [LinearMap.smul_apply, next_pure] using h }
  pure := next_pure k R M Y m S

private def build : (m : ℕ) → LiftSpec k R M Y m
  | 0 => atZero k R M Y
  | m + 1 => nextSpec k R M Y m (build m)

/-- Recursive normalized tensor lift on the actual n-letter carrier. -/
def lift (m : ℕ) : LocalGood k R M Y m →ₗ[k] (stage k M m →ₗ[k] Y) :=
  (build k R M Y m).out

theorem lift_pure (m : ℕ) (F : LocalGood k R M Y m) (w : Fin m → R) (x : stage k M 0) :
    lift k R M Y m F (GenericRaw.pack k M m w x) = F.val w x :=
  (build k R M Y m).pure F w x

section Actual
variable {N : Coh R}

/-- The actual normalized coface, with source arity n and target stage t. -/
def coface (n t : ℕ) :
    GenericRaw.RowAt k M N n t →ₗ[k] GenericRaw.RowAt k M N (n + 1) t :=
  (lift k R M (stage k N t) (n + 1)).comp (GenericCurry.actual k R n t)

theorem coface_pure (n t : ℕ) (g : GenericRaw.RowAt k M N n t)
    (w : Fin (n + 1) → R) (x : stage k M 0) :
    coface k R M n t g (GenericRaw.pack k M (n + 1) w x) = GenericRaw.raw k n t g w x := by
  change lift k R M (stage k N t) (n + 1) (GenericCurry.actual k R n t g)
      (GenericRaw.pack k M (n + 1) w x) = _
  rw [lift_pure, GenericCurry.actual_apply]

end Actual

#print axioms ext_packed
#print axioms lift_pure
#print axioms coface_pure

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericTensorDescend
end
