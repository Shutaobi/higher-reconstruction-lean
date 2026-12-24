import HigherReconstruction.PaperJoins.Sec051ActualCechAllClassesAndPrincipalExtCoboundaries

/- Base change of the native UNREDUCED Cech cokernel. A proof by the
actual fractions avoids any assumption that either localization map is mono. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
universe u
variable {R Z B : Type u} [CommRing R] [CommRing Z] [Algebra R Z] [AddCommGroup B]
    [Module R B] [Module Z B] [IsScalarTower R Z B]
variable (t : R)
local notation "τ" => algebraMap R Z t

private theorem comparePowerAction51 (n : ℕ) (x : B) :
    τ^n • x = t^n • x := by rw [← map_pow (algebraMap R Z) t n, IsScalarTower.algebraMap_smul]

private theorem layerEqCommon51 {S M : Type u} [CommRing S] [AddCommGroup M] [Module S M]
    (s : S) (n m : ℕ) (x y : M) :
    Loc.layer s M n x = Loc.layer s M m y ↔
      ∃ (q : ℕ) (z : M), s^q • (s^m • x - s^n • y) = s^q • (s^(n+m) • z) := by
  rw [actualLayerShift51 s n m x, actualLayerShift51 s m n y, Nat.add_comm m n,
    ← sub_eq_zero, ← map_sub, actualLayerZeroEventually51]

/-- Same numerator-relations on the two actual rings of scalars. In particular
the result includes the torsion discarded by algorithms cancelling the parameter. -/
theorem actualFractionEqualityIffAfterChangeOfScalars51 (n m : ℕ) (x y : B) :
    Loc.layer τ B n x = Loc.layer τ B m y ↔
      Loc.layer t B n x = Loc.layer t B m y := by
  rw [layerEqCommon51,layerEqCommon51]
  simp only [comparePowerAction51 (Z:=Z) t]

/-- Descend equalities of actual source and target layer presentations without
choosing a basis. The temporary choices are eliminated by the layer read. -/
private def fromSourceLayers51 {X Y : Type u} (p : ℕ → B → X) (q : ℕ → B → Y)
    (rep : ∀ x, ∃ (n : ℕ) (a : B), p n a = x) (x : X) : Y :=
  q (Classical.choose (rep x)) (Classical.choose (Classical.choose_spec (rep x)))

omit [AddCommGroup B] in
private theorem fromSourceAtLayer51 {X Y : Type u} (p : ℕ → B → X) (q : ℕ → B → Y)
    (rep : ∀ x, ∃ (n : ℕ) (a : B), p n a = x)
    (pres : ∀ n m a b, p n a = p m b → q n a = q m b) (n : ℕ) (a : B) :
    fromSourceLayers51 p q rep (p n a) = q n a :=
  pres _ _ _ _ (Classical.choose_spec (Classical.choose_spec (rep (p n a))))

private def toBaseLayer51 : Loc.H τ B → Loc.H t B :=
  fromSourceLayers51 (fun n x => Loc.layer τ B n x) (fun n x => Loc.layer t B n x)
    (Loc.rep τ B)

private theorem toBaseAtLayer51 (n : ℕ) (x : B) :
    toBaseLayer51 (Z:=Z) t (Loc.layer τ B n x) = Loc.layer t B n x :=
  fromSourceAtLayer51 _ _ _ (fun i j v w =>
    (actualFractionEqualityIffAfterChangeOfScalars51 (Z:=Z) t i j v w).mp) n x

/-- Canonical comparison between the native central-coefficient cokernel and
the native R-coefficient cokernel; its explicit read is identity on fractions. -/
def actualCechAlongOriginalScalars51 : Loc.H τ B ≃+ Loc.H t B where
  toFun := toBaseLayer51 (Z:=Z) t
  invFun := fromSourceLayers51 (fun n x => Loc.layer t B n x) (fun n x => Loc.layer τ B n x)
    (Loc.rep t B)
  left_inv z := by
    obtain ⟨n,x,rfl⟩ := Loc.rep τ B z
    rw [toBaseAtLayer51]
    exact fromSourceAtLayer51 _ _ _ (fun i j v w =>
      (actualFractionEqualityIffAfterChangeOfScalars51 (Z:=Z) t i j v w).mpr) n x
  right_inv z := by
    obtain ⟨n,x,rfl⟩ := Loc.rep t B z
    rw [fromSourceAtLayer51 _ _ _ (fun i j v w =>
      (actualFractionEqualityIffAfterChangeOfScalars51 (Z:=Z) t i j v w).mpr) n x]
    exact toBaseAtLayer51 (Z:=Z) t n x
  map_add' x y := by
    obtain ⟨n,a,rfl⟩ := Loc.rep τ B x
    obtain ⟨m,b,rfl⟩ := Loc.rep τ B y
    rw [Loc.merge, toBaseAtLayer51, toBaseAtLayer51, toBaseAtLayer51, Loc.merge,
      comparePowerAction51, comparePowerAction51]

theorem actualCechAlongOriginalScalars_layer51 (n : ℕ) (x : B) :
    actualCechAlongOriginalScalars51 (Z:=Z) t (Loc.layer τ B n x) = Loc.layer t B n x :=
  toBaseAtLayer51 (Z:=Z) t n x

theorem actualCechAlongOriginalScalars_smul51 (r : R) (z : Loc.H τ B) :
    actualCechAlongOriginalScalars51 (Z:=Z) t ((algebraMap R Z r) • z) =
      r • actualCechAlongOriginalScalars51 (Z:=Z) t z := by
  obtain ⟨n,x,rfl⟩ := Loc.rep τ B z
  calc
    _ = actualCechAlongOriginalScalars51 (Z:=Z) t
        (Loc.layer τ B n ((algebraMap R Z r) • x)) :=
      congrArg (actualCechAlongOriginalScalars51 (Z:=Z) t)
        ((Loc.layer τ B n).map_smul (algebraMap R Z r) x).symm
    _ = Loc.layer t B n ((algebraMap R Z r) • x) :=
      actualCechAlongOriginalScalars_layer51 (Z:=Z) t n _
    _ = _ := by rw [IsScalarTower.algebraMap_smul,map_smul,
      actualCechAlongOriginalScalars_layer51]

/-- One naturality on each centre-linear endomorphism suffices for the actual
b(-a) sandwich. On the R side this is literal restriction of the map. -/
theorem actualCechAlongOriginalScalars_natural51 (f : B →ₗ[Z] B) (z : Loc.H τ B) :
    actualCechAlongOriginalScalars51 t (Loc.onH τ B f z) =
      Loc.onH t B (f.restrictScalars R) (actualCechAlongOriginalScalars51 (Z:=Z) t z) := by
  obtain ⟨n,x,rfl⟩ := Loc.rep τ B z
  rw [Loc.onH_layer,actualCechAlongOriginalScalars_layer51,
    actualCechAlongOriginalScalars_layer51,Loc.onH_layer]
  rfl

#print axioms actualCechAlongOriginalScalars_natural51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt
end
