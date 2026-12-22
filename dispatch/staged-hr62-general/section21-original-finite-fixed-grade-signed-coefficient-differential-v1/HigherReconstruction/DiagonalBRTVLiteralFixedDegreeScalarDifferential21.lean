import HigherReconstruction.DiagonalBRTVLiteralMatrixSlot31

/-! Original finite, integral-grade literal Hom slots under coefficient
extension. Both factors retain the same homogeneous basis and the same
signed differential expression. There is no flatness or cohomology claim. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v w z
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

private theorem literalEntryCoeff_mul21 {P Q R : Type*} [Fintype Q]
    (g : A →+* B) (x : Matrix P Q A) (y : Matrix Q R A) :
    (x * y).map g = x.map g * y.map g := by
  ext i j : 1
  change g ((x * y) i j) = (x.map g * y.map g) i j
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]

def literalEntryCoeffSlot21 (g : A →+* B) (S T : Shape) (n : ℤ) :
    S.entries T A n →ₛₗ[g] S.entries T B n where
  toFun x := ⟨x.val.map g, fun i j h => (congrArg g (x.property i j h)).trans (map_zero g)⟩
  map_add' x y := Subtype.ext (Matrix.ext fun i j => map_add g (x.val i j) (y.val i j))
  map_smul' a x := Subtype.ext (Matrix.ext fun i j => map_mul g a (x.val i j))

open scoped Classical in
def literalEntryCoeffFactor21 (g : A →+* B) {f : A} (Q : Factor A f) : Factor B (g f) where
  size := Q.size
  D := Q.D.map g
  odd := (literalEntryCoeffSlot21 g Q.size Q.size 1 ⟨Q.D,Q.odd⟩).property
  square := by
    calc
      Q.D.map g * Q.D.map g = (Q.D * Q.D).map g :=
        (literalEntryCoeff_mul21 g Q.D Q.D).symm
      _ = (f • (1 : Matrix Q.size.idx Q.size.idx A)).map g :=
        congrArg (fun x : Matrix Q.size.idx Q.size.idx A => x.map g) Q.square
      _ = g f • (1 : Matrix Q.size.idx Q.size.idx B) := by
        ext i j : 1
        change g (f * (1 : Matrix Q.size.idx Q.size.idx A) i j) =
          g f * (1 : Matrix Q.size.idx Q.size.idx B) i j
        rw [map_mul]
        by_cases h : i = j <;> simp [Matrix.one_apply,h]

abbrev literalEntryCoeffLabel21 (g : A →+* B) {f : A} (Q : Label f) : Label (g f) :=
  ULift.up (literalEntryCoeffFactor21 g Q.down)

private theorem literalEntryCoeff_signedRow21 (g : A →+* B) (S T : Shape) (n : ℤ)
    (Dq : Matrix S.idx S.idx A) (Dt : Matrix T.idx T.idx A) (x : Matrix T.idx S.idx A) :
    (Dt * x - twist n (x * Dq)).map g =
      Dt.map g * x.map g - twist n (x.map g * Dq.map g) := by
  let e : Matrix T.idx S.idx A →+ Matrix T.idx S.idx B :=
    { toFun := fun y => y.map g
      map_zero' := Matrix.ext fun _ _ => map_zero g
      map_add' := fun y z => Matrix.ext fun i j => map_add g (y i j) (z i j) }
  change e (Dt * x - twist n (x * Dq)) = _
  have hL : e (Dt * x) = Dt.map g * x.map g := literalEntryCoeff_mul21 g Dt x
  have hR : e (x * Dq) = x.map g * Dq.map g := literalEntryCoeff_mul21 g x Dq
  rw [map_sub,twist_map,hL,hR]

variable {k : Type w} {K : Type z} [Field k] [Field K]
variable (g : A →+* B) (φ : k →+* A) (ψ : K →+* B) {f : A}

def literalEntryCoeffNativeSlot21 (Q T : Label f) (n : ℤ)
    (x : ((literal φ f).dg.hom Q T).X n) :
    ((literal ψ (g f)).dg.hom (literalEntryCoeffLabel21 g Q) (literalEntryCoeffLabel21 g T)).X n :=
  literalMatrixFromSlot31 ψ (literalEntryCoeffLabel21 g Q) (literalEntryCoeffLabel21 g T) n
    (literalEntryCoeffSlot21 g Q.down.size T.down.size n (literalMatrixToSlot31 φ Q T n x))

theorem literalEntryCoeffNativeSlot_raw21 (Q T : Label f) (n : ℤ)
    (x : ((literal φ f).dg.hom Q T).X n) :
    raw ψ (q:=literalEntryCoeffLabel21 g Q) (r:=literalEntryCoeffLabel21 g T) (n:=n)
      (literalEntryCoeffNativeSlot21 g φ ψ Q T n x) = (raw φ (q:=Q) (r:=T) (n:=n) x).map g := by
  calc
    _ = (literalEntryCoeffSlot21 g Q.down.size T.down.size n (literalMatrixToSlot31 φ Q T n x)).val :=
      literalMatrixFromSlot_raw31 ψ (literalEntryCoeffLabel21 g Q) (literalEntryCoeffLabel21 g T) n _
    _ = _ := congrArg (fun y : Matrix T.down.size.idx Q.down.size.idx A => y.map g)
      (literalMatrixToSlot_val31 φ Q T n x)

theorem literalEntryCoeffNativeSlot_d21 (Q T : Label f) (n : ℤ)
    (x : ((literal φ f).dg.hom Q T).X n) :
    ((literal ψ (g f)).dg.hom (literalEntryCoeffLabel21 g Q) (literalEntryCoeffLabel21 g T)).d n
      (literalEntryCoeffNativeSlot21 g φ ψ Q T n x) =
    literalEntryCoeffNativeSlot21 g φ ψ Q T (n+1) (((literal φ f).dg.hom Q T).d n x) := by
  apply literalMatrixRaw_injective31 ψ (literalEntryCoeffLabel21 g Q)
    (literalEntryCoeffLabel21 g T) (n+1)
  rw [entry_d ψ (literalEntryCoeffNativeSlot21 g φ ψ Q T n x),
    literalEntryCoeffNativeSlot_raw21 g φ ψ Q T n x,
    literalEntryCoeffNativeSlot_raw21 g φ ψ Q T (n+1) (((literal φ f).dg.hom Q T).d n x),
    entry_d φ x]
  exact (literalEntryCoeff_signedRow21 g Q.down.size T.down.size n
    Q.down.D T.down.D (raw φ (q:=Q) (r:=T) (n:=n) x)).symm

#print axioms literalEntryCoeffSlot21
#print axioms literalEntryCoeffFactor21
#print axioms literalEntryCoeffNativeSlot_raw21
#print axioms literalEntryCoeffNativeSlot_d21

end HigherReconstruction.PointRecovery.Morita.Z2
end
