import HigherReconstruction.HHBarCharPrismPrincipalJetTerms31
import HigherReconstruction.HHBarCharPrismRegularScalarExact31

/-! The same actual quotient, with linearity over the literal scalar
quotient. Exactness uses the explicit original principal-scalar primitive. -/
noncomputable section
namespace HigherReconstruction.DiagonalTower
universe u v

variable {R : Type u} [CommRing R] (C : Cochain.{u,v} R) (r : R)

def principalScalarJetD31 (n : ℤ) :
    principalScalarTerm31 C r n →ₗ[R ⧸ principalScalarIdeal31 r]
      principalScalarTerm31 C r (n + 1) where
  toFun := principalScalarBaseD31 C r n
  map_add' := (principalScalarBaseD31 C r n).map_add
  map_smul' a x := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := (principalScalarSub31 C r n).mkQ_surjective x
    change (principalScalarBaseD31 C r n)
        (Ideal.Quotient.mk (principalScalarIdeal31 r) b • principalScalarReduction31 C r n y) =
      Ideal.Quotient.mk (principalScalarIdeal31 r) b • principalScalarReduction31 C r (n + 1) (C.d n y)
    rw [← (principalScalarReduction31 C r n).map_smulₛₗ,
      ← (principalScalarReduction31 C r (n + 1)).map_smulₛₗ]
    change (principalScalarSub31 C r (n + 1)).mkQ (C.d n (b • y)) =
      (principalScalarSub31 C r (n + 1)).mkQ (b • C.d n y)
    rw [map_smul]

def principalScalarJetCochain31 : Cochain.{u,v} (R ⧸ principalScalarIdeal31 r) where
  X n := principalScalarTerm31 C r n
  d n := principalScalarJetD31 C r n
  dd n x := by
    obtain ⟨y, rfl⟩ := (principalScalarSub31 C r n).mkQ_surjective x
    change (principalScalarSub31 C r (n + 1 + 1)).mkQ (C.d (n + 1) (C.d n y)) = 0
    rw [C.dd, map_zero]

theorem principalScalarJetCochain_exact31
    (regular : ∀ n : ℤ, Function.Injective (fun x : C.X n => r • x))
    (exact₀ : ∀ (n : ℤ) (x : C.X (n + 1)), C.d (n + 1) x = 0 →
      ∃ a : C.X n, C.d n a = x)
    (n : ℤ) (x : (principalScalarJetCochain31 C r).X (n + 1))
    (hx : (principalScalarJetCochain31 C r).d (n + 1) x = 0) :
    ∃ a : (principalScalarJetCochain31 C r).X n, (principalScalarJetCochain31 C r).d n a = x := by
  obtain ⟨v, rfl⟩ := (principalScalarSub31 C r (n + 1)).mkQ_surjective x
  have hv : (principalScalarSub31 C r (n + 1 + 1)).mkQ (C.d (n + 1) v) = 0 := hx
  obtain ⟨y, hy⟩ := (principalScalarSub_mem31 C r (n + 1 + 1) (C.d (n + 1) v)).mp
    ((Submodule.Quotient.mk_eq_zero _).mp hv)
  obtain ⟨a, w, ha⟩ := principalScalar_exact_modulo31 C r regular exact₀ n v y hy.symm
  refine ⟨(principalScalarSub31 C r n).mkQ a, ?_⟩
  change (principalScalarSub31 C r (n + 1)).mkQ (C.d n a) =
    (principalScalarSub31 C r (n + 1)).mkQ v
  have hw : r • w ∈ principalScalarSub31 C r (n + 1) :=
    (principalScalarSub_mem31 C r (n + 1) (r • w)).mpr ⟨w, rfl⟩
  have hwzero : (principalScalarSub31 C r (n + 1)).mkQ (r • w) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hw
  rw [ha, map_sub, hwzero, sub_zero]

#print axioms principalScalarJetD31
#print axioms principalScalarJetCochain31
#print axioms principalScalarJetCochain_exact31
end HigherReconstruction.DiagonalTower
