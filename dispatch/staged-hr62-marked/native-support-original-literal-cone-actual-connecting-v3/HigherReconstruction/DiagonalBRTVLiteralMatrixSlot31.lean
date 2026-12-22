import HigherReconstruction.DiagonalBRTVEntryFormula

/-! A generic original literal Hom slot is exactly the prescribed
matrix entries submodule. Pin all of its indices before elaborating
any suspension, so no curved table comparison is inferred through
an untyped subtype constructor. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}

def literalMatrixFromSlot31 (U V : Label f) (n : ℤ)
    (x : U.down.size.entries V.down.size A n) :
    ((literal φ f).dg.hom U V).X n := x

def literalMatrixToSlot31 (U V : Label f) (n : ℤ)
    (x : ((literal φ f).dg.hom U V).X n) :
    U.down.size.entries V.down.size A n := x

theorem literalMatrixFromSlot_raw31 (U V : Label f) (n : ℤ)
    (x : U.down.size.entries V.down.size A n) :
    raw φ (q:=U) (r:=V) (n:=n) (literalMatrixFromSlot31 φ U V n x)=x.val := rfl

theorem literalMatrixToSlot_val31 (U V : Label f) (n : ℤ)
    (x : ((literal φ f).dg.hom U V).X n) :
    (literalMatrixToSlot31 φ U V n x).val=raw φ (q:=U) (r:=V) (n:=n) x := rfl

theorem literalMatrixRaw_injective31 (U V : Label f) (n : ℤ) :
    Function.Injective (raw φ (q:=U) (r:=V) (n:=n)) := by
  intro x y e
  exact congrArg (literalMatrixFromSlot31 φ U V n)
    (show literalMatrixToSlot31 φ U V n x=literalMatrixToSlot31 φ U V n y from Subtype.ext e)

theorem literalMatrixRaw_sub31 (U V : Label f) (n : ℤ)
    (x y : ((literal φ f).dg.hom U V).X n) :
    raw φ (q:=U) (r:=V) (n:=n) (x-y)=
      raw φ (q:=U) (r:=V) (n:=n) x - raw φ (q:=U) (r:=V) (n:=n) y := rfl

theorem literalMatrixRaw_neg31 (U V : Label f) (n : ℤ)
    (x : ((literal φ f).dg.hom U V).X n) :
    raw φ (q:=U) (r:=V) (n:=n) (-x)=-(raw φ (q:=U) (r:=V) (n:=n) x) := rfl

theorem literalMatrixRaw_zero31 (U V : Label f) (n : ℤ) :
    raw φ (q:=U) (r:=V) (n:=n) 0=0 := rfl

#print axioms literalMatrixFromSlot_raw31
#print axioms literalMatrixToSlot_val31
#print axioms literalMatrixRaw_injective31
#print axioms literalMatrixRaw_sub31
#print axioms literalMatrixRaw_neg31
#print axioms literalMatrixRaw_zero31
end HigherReconstruction.PointRecovery.Morita.Z2
end
