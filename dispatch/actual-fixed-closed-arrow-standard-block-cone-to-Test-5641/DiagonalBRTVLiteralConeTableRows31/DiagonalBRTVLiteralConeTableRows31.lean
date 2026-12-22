import HigherReconstruction.DiagonalBRTVLiteralStandardBlockCone31
import HigherReconstruction.DiagonalBRTVLiteralConeRawRowJoin31
import HigherReconstruction.DiagonalBRTVLiteralMatrixSlot31

/-! The actual native cone Check rows, through the genuine literal
matrix slots. The proofs of all three parity memberships take place
on the fixed Shape entries, before rebuilding any Table cochain. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q T : Factor A f) {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
variable (U : Label f)
private abbrev literalConeRowsTable31 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalConeRowsTable31 φ f
local notation "Q₀" => (ULift.up Q : Label f)
local notation "T₀" => (ULift.up T : Label f)
local notation "C₀" => (ULift.up (Factor.literalConeFactor31 Q T g h hg) : Label f)
local notation "S₀" => Factor.literalConeShape31 Q T
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private def literalConeRowJoinSlots31 (n : ℤ)
    (a : U.down.size.entries T.size A n) (b : U.down.size.entries Q.size A (n+1)) :
    U.down.size.entries (S₀) A n := by
  refine ⟨literalConeRawRowJoin31 a.val b.val,?_⟩
  apply (U.down.size.parity (S₀) A _ n).mpr
  rintro (y|y) x e
  · exact (U.down.size.parity T.size A _ n).mp a.property y x e
  · exact (U.down.size.parity Q.size A _ (n+1)).mp b.property y x (by
      change (n+(Q.size.w y+1))%2 ≠ U.down.size.w x%2 at e
      omega)

private def literalConeRowLeftSlots31 (n : ℤ) (a : U.down.size.entries (S₀) A n) :
    U.down.size.entries T.size A n := by
  refine ⟨Matrix.of (fun x y => a.val (Sum.inl x) y),?_⟩
  apply (U.down.size.parity T.size A _ n).mpr
  intro x y e
  exact (U.down.size.parity (S₀) A _ n).mp a.property (Sum.inl x) y e

private def literalConeRowRightSlots31 (n : ℤ) (a : U.down.size.entries (S₀) A n) :
    U.down.size.entries Q.size A (n+1) := by
  refine ⟨Matrix.of (fun x y => a.val (Sum.inr x) y),?_⟩
  apply (U.down.size.parity Q.size A _ (n+1)).mpr
  intro x y e
  apply (U.down.size.parity (S₀) A _ n).mp a.property (Sum.inr x) y
  change (n+(Q.size.w x+1))%2 ≠ U.down.size.w y%2
  omega

def literalConeRowJoin31 (n : ℤ) (a : ((L₀).hom U (T₀)).X n) (b : ((L₀).hom U (Q₀)).X (n+1)) :
    ((L₀).hom U (C₀)).X n :=
  literalMatrixFromSlot31 φ U (C₀) n
    (literalConeRowJoinSlots31 Q T U n (literalMatrixToSlot31 φ U (T₀) n a)
      (literalMatrixToSlot31 φ U (Q₀) (n+1) b))

def literalConeRowLeft31 (n : ℤ) (a : ((L₀).hom U (C₀)).X n) : ((L₀).hom U (T₀)).X n :=
  literalMatrixFromSlot31 φ U (T₀) n
    (literalConeRowLeftSlots31 Q T U n (literalMatrixToSlot31 φ U (C₀) n a))

def literalConeRowRight31 (n : ℤ) (a : ((L₀).hom U (C₀)).X n) : ((L₀).hom U (Q₀)).X (n+1) :=
  literalMatrixFromSlot31 φ U (Q₀) (n+1)
    (literalConeRowRightSlots31 Q T U n (literalMatrixToSlot31 φ U (C₀) n a))

theorem literalConeRowJoin_raw31 (n : ℤ) (a : ((L₀).hom U (T₀)).X n) (b : ((L₀).hom U (Q₀)).X (n+1)) :
    raw φ (q:=U) (r:=C₀) (n:=n) (literalConeRowJoin31 φ Q T h hg U n a b) =
      literalConeRawRowJoin31 (raw φ (q:=U) (r:=T₀) (n:=n) a) (raw φ (q:=U) (r:=Q₀) (n:=n+1) b) := rfl

theorem literalConeRowJoin_bij31 (n : ℤ) :
    Function.Bijective (fun x : ((L₀).hom U (T₀)).X n × ((L₀).hom U (Q₀)).X (n+1) =>
      literalConeRowJoin31 φ Q T h hg U n x.1 x.2) := by
  constructor
  · intro x y e
    apply Prod.ext
    · apply literalMatrixRaw_injective31 φ U (T₀) n
      ext i j
      have he := congrArg (fun m : ((L₀).hom U (C₀)).X n =>
        raw φ (q:=U) (r:=C₀) (n:=n) m (Sum.inl i) j) e
      simpa only [literalConeRowJoin_raw31] using he
    · apply literalMatrixRaw_injective31 φ U (Q₀) (n+1)
      ext i j
      have he := congrArg (fun m : ((L₀).hom U (C₀)).X n =>
        raw φ (q:=U) (r:=C₀) (n:=n) m (Sum.inr i) j) e
      simpa only [literalConeRowJoin_raw31] using he
  · intro a
    refine ⟨(literalConeRowLeft31 φ Q T h hg U n a,literalConeRowRight31 φ Q T h hg U n a),?_⟩
    apply literalMatrixRaw_injective31 φ U (C₀) n
    ext i j
    cases i <;> rfl

#print axioms literalConeRowJoin31
#print axioms literalConeRowLeft31
#print axioms literalConeRowRight31
#print axioms literalConeRowJoin_raw31
#print axioms literalConeRowJoin_bij31
end HigherReconstruction.PointRecovery.Morita.Z2
end
