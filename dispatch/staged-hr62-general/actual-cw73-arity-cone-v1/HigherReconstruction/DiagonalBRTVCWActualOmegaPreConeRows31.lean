import HigherReconstruction.DiagonalBRTVCWActualOmegaArityRows31
import HigherReconstruction.DiagonalBRTVCWOmegaProjectiveBoundedTarget31
import HigherReconstruction.DiagonalAcyclic

/-! Row readback in the *actual* cone of fixed-Ω precomposition. The
raw differential reads the genuine same arity-row cone if every lower
row vanishes. Its degreewise finite bound uses bounded A, B and T,
not finite-dimensionality or projectivity. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CWArityRows31
open DiagonalTower (Chain)
open DiagonalTriangle (mappingCone)
open BoundedSingularStage (Carrier)
open BoundedSingularStageComplex (stageComplex)
open BoundedSingularPreStage (pre preChain)
open OmegaArityStrip31 (omegaBoundedArityCeil31 omegaBounded_above_arity31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}
variable (f : Chain A.cochain B.cochain) (T : BoundedCoh R) (t : ℕ)

abbrev ActualOmegaPreCone31 := mappingCone (preChain k (A:=A) (B:=B) (C:=T) f t)
abbrev ActualOmegaRowCone31 (p : ℕ) := mappingCone (omegaRowPreChain31 k f T p t)

def omegaPreCone_read31 (q : ℤ) (p : ℕ) (x : (ActualOmegaPreCone31 k f T t).X q) :
    (ActualOmegaRowCone31 k f T t p).X q := (x.1 p,x.2 p)

def omegaPreCone_place31 (q : ℤ) (p : ℕ) (x : (ActualOmegaRowCone31 k f T t p).X q) :
    (ActualOmegaPreCone31 k f T t).X q := (omegaPlaceRow31 k x.1,omegaPlaceRow31 k x.2)

theorem omegaPreCone_read_zero31 (q : ℤ) (p : ℕ) :
    omegaPreCone_read31 k f T t q p 0 = 0 := rfl

theorem omegaPreCone_read_sub31 (q : ℤ) (p : ℕ) (x y : (ActualOmegaPreCone31 k f T t).X q) :
    omegaPreCone_read31 k f T t q p (x-y) =
      omegaPreCone_read31 k f T t q p x - omegaPreCone_read31 k f T t q p y := rfl

theorem omegaPreCone_read_same31 (q : ℤ) (p : ℕ) (a : (ActualOmegaRowCone31 k f T t p).X q) :
    omegaPreCone_read31 k f T t q p (omegaPreCone_place31 k f T t q p a) = a :=
  Prod.ext (omegaPlaceRow_same31 k a.1) (omegaPlaceRow_same31 k a.2)

theorem omegaPreCone_read_other31 (q : ℤ) {p l : ℕ} (a : (ActualOmegaRowCone31 k f T t p).X q)
    (h : l ≠ p) : omegaPreCone_read31 k f T t q l (omegaPreCone_place31 k f T t q p a) = 0 :=
  Prod.ext (omegaPlaceRow_other31 k a.1 h) (omegaPlaceRow_other31 k a.2 h)

theorem omegaPreCone_ext_zero31 (q : ℤ) (x : (ActualOmegaPreCone31 k f T t).X q)
    (h : ∀ p, omegaPreCone_read31 k f T t q p x = 0) : x = 0 :=
  Prod.ext (funext fun p => congrArg Prod.fst (h p)) (funext fun p => congrArg Prod.snd (h p))

theorem omegaPreCone_d_read_of_lower31 (q : ℤ) (p : ℕ) (x : (ActualOmegaPreCone31 k f T t).X q)
    (h : ∀ l < p, omegaPreCone_read31 k f T t q l x = 0) :
    omegaPreCone_read31 k f T t (q+1) p ((ActualOmegaPreCone31 k f T t).d q x) =
      (ActualOmegaRowCone31 k f T t p).d q (omegaPreCone_read31 k f T t q p x) := by
  have hA : ∀ l < p, x.1 l = 0 := fun l hl => congrArg Prod.fst (h l hl)
  have hB : ∀ l < p, x.2 l = 0 := fun l hl => congrArg Prod.snd (h l hl)
  apply Prod.ext
  · change ((stageComplex k A T t).d q x.1) p + pre k (A:=A) (B:=B) (C:=T) f (q+1) t x.2 p =
      omegaRowD31 k A T p t q (x.1 p) + omegaRowPreMap31 k f T p t (q+1) (x.2 p)
    rw [omegaRowPre_read31]
    exact congrArg₂ (· + ·) (omegaStageD_read_of_lower31 k p t q x.1 hA) rfl
  · change -((stageComplex k B T t).d (q+1) x.2) p =
      -omegaRowD31 k B T p t (q+1) (x.2 p)
    exact congrArg Neg.neg (omegaStageD_read_of_lower31 k p t (q+1) x.2 hB)

def omegaPreCone_arityCeil31 (A B T : BoundedCoh R) (t : ℕ) (q : ℤ) : ℕ :=
  max (omegaBoundedArityCeil31 A T q t) (omegaBoundedArityCeil31 B T (q+1) t)

theorem omegaPreCone_read_above31 (q : ℤ) (p : ℕ) (x : (ActualOmegaPreCone31 k f T t).X q)
    (h : omegaPreCone_arityCeil31 A B T t q < p) :
    omegaPreCone_read31 k f T t q p x = 0 := by
  have ha : omegaBoundedArityCeil31 A T q t < p := lt_of_le_of_lt (le_max_left _ _) h
  have hb : omegaBoundedArityCeil31 B T (q+1) t < p := lt_of_le_of_lt (le_max_right _ _) h
  exact Prod.ext
    (funext fun i => omegaBounded_above_arity31 k A T q p t ha x.1 i)
    (funext fun i => omegaBounded_above_arity31 k B T (q+1) p t hb x.2 i)

#print axioms omegaPreCone_d_read_of_lower31
#print axioms omegaPreCone_read_above31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CWArityRows31
end
