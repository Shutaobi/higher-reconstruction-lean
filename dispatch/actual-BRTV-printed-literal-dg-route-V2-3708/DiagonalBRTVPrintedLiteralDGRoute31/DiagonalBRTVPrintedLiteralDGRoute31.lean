import HigherReconstruction.DiagonalBRTVPrintedLiteralCommD31

/-! Use the original RowsIso constructor on the actual literal MF,
with the verified printed BRTV phase in every grade. The result is
a true dg re-coordinatization, identity on labels and raw degree 0,
not an ordinary equivalence promoted to a dg one. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]
variable (φ : k →+* A) {F : A}
variable {Q R S : Label F} {n m j : ℤ}
set_option maxRecDepth 4300

def brtvDegreePhaseLinearEquiv31 (k : Type u) [Field k]
    (M : Type v) [AddCommGroup M] [Module k M] (n : ℤ) : M ≃ₗ[k] M where
  toFun := brtvDegreePhase31 n
  invFun := brtvDegreePhase31 n
  left_inv := brtvDegreePhase_twice31 n
  right_inv := brtvDegreePhase_twice31 n
  map_add' x y := by
    by_cases h : n % 4 = 1 ∨ n % 4 = 2 <;> simp [brtvDegreePhase31,h]
    exact add_comm (-y) (-x)
  map_smul' a x := by
    by_cases h : n % 4 = 1 ∨ n % 4 = 2 <;> simp [brtvDegreePhase31,h]

def brtvPrintedRows31 (F : A) : (literal φ F).dg.RowsIso where
  X Q R n := ((literal φ F).dg.hom Q R).X n
  group Q R n := inferInstanceAs (AddCommGroup (((literal φ F).dg.hom Q R).X n))
  module Q R n := inferInstanceAs (Module k (((literal φ F).dg.hom Q R).X n))
  e Q R n := brtvDegreePhaseLinearEquiv31 k (((literal φ F).dg.hom Q R).X n) n

def brtvPrintedLiteralCategory31 (F : A) : PointRecovery.Morita.Category.{u,v,v+1} k :=
  ⟨Label F,(brtvPrintedRows31 φ F).rebase⟩

theorem brtvPrintedLiteralCategory_d31 (x : ((literal φ F).dg.hom Q R).X n) :
    ((brtvPrintedLiteralCategory31 φ F).dg.hom Q R).d n x = brtvPrintedLiteralD31 φ x := by
  change brtvDegreePhase31 (n+1)
    (((literal φ F).dg.hom Q R).d n (brtvDegreePhase31 n x)) = brtvPrintedLiteralD31 φ x
  rw [← brtvPrintedLiteralD_rephase31,brtvDegreePhase_twice31]

theorem brtvPrintedLiteralCategory_mul31 (e : n+m=j)
    (y : ((literal φ F).dg.hom R S).X n) (x : ((literal φ F).dg.hom Q R).X m) :
    (brtvPrintedLiteralCategory31 φ F).dg.m e y x = brtvPrintedLiteralMul31 φ e y x := by
  change brtvDegreePhase31 j
    ((literal φ F).dg.m e (brtvDegreePhase31 n y) (brtvDegreePhase31 m x)) =
      brtvPrintedLiteralMul31 φ e y x
  rw [← brtvPrintedLiteralMul_rephase31,brtvDegreePhase_twice31]

def brtvLiteralToPrintedQuasiEquiv31 (F : A) :
    QuasiEquivalence (literal φ F) (brtvPrintedLiteralCategory31 φ F) where
  toEmbedding := ⟨id,(brtvPrintedRows31 φ F).forward⟩
  dense Q := ⟨Q,⟨Table.Match.refl _ Q⟩⟩

def brtvLiteralToPrintedRoute31 (F : A) :
    Route (literal φ F) (brtvPrintedLiteralCategory31 φ F) :=
  .forward (brtvLiteralToPrintedQuasiEquiv31 φ F)

theorem brtvLiteralToPrintedRoute_carriesSame31 (Q : Label F) :
    (brtvLiteralToPrintedRoute31 φ F).carries Q Q :=
  ⟨Table.Match.refl _ Q⟩

theorem brtvLiteralToPrintedQuasiEquiv_zeroRaw31 (x : ((literal φ F).dg.hom Q R).X 0) :
    ((brtvLiteralToPrintedQuasiEquiv31 φ F).toEmbedding.arrow.f Q R).app 0 x = x :=
  brtvDegreePhase_zero31 x

#print axioms brtvPrintedLiteralCategory_d31
#print axioms brtvPrintedLiteralCategory_mul31
#print axioms brtvLiteralToPrintedQuasiEquiv31
#print axioms brtvLiteralToPrintedRoute31
#print axioms brtvLiteralToPrintedRoute_carriesSame31
#print axioms brtvLiteralToPrintedQuasiEquiv_zeroRaw31
end HigherReconstruction.PointRecovery.Morita.Z2
end
