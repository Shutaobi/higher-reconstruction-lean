import HigherReconstruction.HHBarCharPrismPrincipalJetTerms31

/-! A bilinear operation descends in both inputs
to the literal principal scalar quotient. This does not assert anything
about Hochschild cohomology or a Morita comparison. -/
noncomputable section

namespace HigherReconstruction.DiagonalTower

universe u v
variable {R : Type u} [CommRing R] (A B C : Cochain.{u,v} R)
    (r : R) (p q m : ℤ)

private def jetQuotientRight31 (f : B.X q →ₗ[R] C.X m) :
    principalScalarTerm31 B r q →ₗ[R] principalScalarTerm31 C r m :=
  (principalScalarSub31 B r q).liftQ ((principalScalarSub31 C r m).mkQ.comp f) (by
    intro y hy
    obtain ⟨z, rfl⟩ := (principalScalarSub_mem31 B r q y).mp hy
    apply LinearMap.mem_ker.mpr
    change (principalScalarSub31 C r m).mkQ (f (r • z)) = 0
    rw [map_smul f]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((principalScalarSub_mem31 C r m _).mpr ⟨f z, rfl⟩))

private def jetRightBilinear31 (F : A.X p →ₗ[R] B.X q →ₗ[R] C.X m) :
    A.X p →ₗ[R] principalScalarTerm31 B r q →ₗ[R] principalScalarTerm31 C r m where
  toFun x := jetQuotientRight31 B C r q m (F x)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := (principalScalarSub31 B r q).mkQ_surjective z
    change (principalScalarSub31 C r m).mkQ (F (x + y) w) =
      (principalScalarSub31 C r m).mkQ (F x w) + (principalScalarSub31 C r m).mkQ (F y w)
    rw [map_add F, LinearMap.add_apply, map_add]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := (principalScalarSub31 B r q).mkQ_surjective z
    change (principalScalarSub31 C r m).mkQ (F (a • x) w) =
      a • (principalScalarSub31 C r m).mkQ (F x w)
    rw [map_smul F, LinearMap.smul_apply, map_smul]

private def jetBaseBilinear31 (F : A.X p →ₗ[R] B.X q →ₗ[R] C.X m) :
    principalScalarTerm31 A r p →ₗ[R]
      principalScalarTerm31 B r q →ₗ[R] principalScalarTerm31 C r m :=
  (principalScalarSub31 A r p).liftQ (jetRightBilinear31 A B C r p q m F) (by
    intro x hx
    obtain ⟨a, rfl⟩ := (principalScalarSub_mem31 A r p x).mp hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := (principalScalarSub31 B r q).mkQ_surjective z
    change (principalScalarSub31 C r m).mkQ (F (r • a) y) = 0
    rw [map_smul F, LinearMap.smul_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((principalScalarSub_mem31 C r m _).mpr ⟨F a y, rfl⟩))

private theorem jet_mk_smul_eq_base31 (a : R) (x : principalScalarTerm31 A r p) :
    Ideal.Quotient.mk (principalScalarIdeal31 r) a • x = a • x := by
  obtain ⟨y, rfl⟩ := (principalScalarSub31 A r p).mkQ_surjective x
  change Ideal.Quotient.mk (principalScalarIdeal31 r) a • principalScalarReduction31 A r p y =
    a • (principalScalarSub31 A r p).mkQ y
  rw [← (principalScalarReduction31 A r p).map_smulₛₗ]
  exact (principalScalarSub31 A r p).mkQ.map_smul a y

/-- The descent is bilinear over the actual quotient ring, not merely
linear over the polynomial ring acting via restriction of scalars. -/
def principalScalarJetBilinear31 (F : A.X p →ₗ[R] B.X q →ₗ[R] C.X m) :
    principalScalarTerm31 A r p →ₗ[R ⧸ principalScalarIdeal31 r]
      principalScalarTerm31 B r q →ₗ[R ⧸ principalScalarIdeal31 r]
        principalScalarTerm31 C r m where
  toFun x :=
    { toFun := jetBaseBilinear31 A B C r p q m F x
      map_add' := (jetBaseBilinear31 A B C r p q m F x).map_add
      map_smul' a y := by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        change jetBaseBilinear31 A B C r p q m F x
            (Ideal.Quotient.mk (principalScalarIdeal31 r) b • y) =
          Ideal.Quotient.mk (principalScalarIdeal31 r) b • jetBaseBilinear31 A B C r p q m F x y
        rw [jet_mk_smul_eq_base31 B r q, jet_mk_smul_eq_base31 C r m, map_smul] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change jetBaseBilinear31 A B C r p q m F (x + y) z =
      jetBaseBilinear31 A B C r p q m F x z + jetBaseBilinear31 A B C r p q m F y z
    rw [map_add, LinearMap.add_apply]
  map_smul' a x := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    apply LinearMap.ext
    intro y
    change jetBaseBilinear31 A B C r p q m F
        (Ideal.Quotient.mk (principalScalarIdeal31 r) b • x) y =
      Ideal.Quotient.mk (principalScalarIdeal31 r) b • jetBaseBilinear31 A B C r p q m F x y
    rw [jet_mk_smul_eq_base31 A r p, jet_mk_smul_eq_base31 C r m,
      map_smul, LinearMap.smul_apply]

theorem principalScalarJetBilinear_mk31 (F : A.X p →ₗ[R] B.X q →ₗ[R] C.X m)
    (x : A.X p) (y : B.X q) :
    principalScalarJetBilinear31 A B C r p q m F
        (principalScalarReduction31 A r p x) (principalScalarReduction31 B r q y) =
      principalScalarReduction31 C r m (F x y) := rfl

#print axioms principalScalarJetBilinear31
#print axioms principalScalarJetBilinear_mk31
end HigherReconstruction.DiagonalTower
