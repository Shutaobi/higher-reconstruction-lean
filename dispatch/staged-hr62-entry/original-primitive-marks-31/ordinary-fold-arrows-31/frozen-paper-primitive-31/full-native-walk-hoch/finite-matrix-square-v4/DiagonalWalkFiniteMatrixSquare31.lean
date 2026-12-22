import HigherReconstruction.DiagonalWalkFiniteMatrixDiffFit31
import HigherReconstruction.DiagonalWalkFiniteMatrixEvalMultilinear31
import HigherReconstruction.DiagonalSignedRawSingletonSquare31

/-! The actual square for a finite native Table. A true framed matrix
algebra provides the audited singleton complex, but neither the original
operators nor the readback are hypotheses. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open Characteristic Characteristic.DiagonalBar Characteristic.DiagonalBar.Paint.Signed
universe u v w v₀ w₀
variable {k : Type u} [Field k] {S : Type w} [Fintype S] [DecidableEq S]
variable {L : Table.{u,max u v,w} k S}
variable {r n : ℤ} {x y : S}
set_option maxHeartbeats 1450000
set_option maxRecDepth 4350
set_option synthInstance.maxHeartbeats 150000
local notation "B" => (Table.single (matrixAlgebra31 L))

theorem rawCoeff31_zero {J : Type w₀} {M : Table.{u,v₀,w₀} k J}
    {x y : J} (a : Walk M x y) (h : a.deg+r=n) :
    rawCoeff31 (0 : RawTerms31 M r) a h = 0 := map_zero (rawCoeffEval31 a h)

theorem MatrixFits31.cons_zero_at {f : RawTerms31 L r}
    (H : MatrixFits31 (rawCoeff31 f) (rawCoeff31 (0 : RawTerms31 B r)))
    {x y z : S} {p : ℤ} (b : (L.hom y z).X p) (a : Walk L x y) :
    rawCoeff31 f (Walk.cons b a) rfl=0 := by
  let n := (Walk.cons b a).deg+r
  have he := H.cons b a (rfl : (Walk.cons b a).deg+r=n)
  rw [rawCoeff31_zero (M:=B)] at he
  have hx := congrArg (fun a : MatrixDegree31 L n => a x z) he.symm
  change (matrixSlot31 L x z n (rawCoeff31 f (Walk.cons b a) rfl)) x z =
    (0 : (L.hom x z).X n) at hx
  rw [matrixSlot31_self] at hx
  exact hx

theorem MatrixFits31.left_zero {f : RawTerms31 L r}
    (H : MatrixFits31 (rawCoeff31 f) (rawCoeff31 (0 : RawTerms31 B r))) : f=0 := by
  funext x y a
  change rawCoeff31 f a (rfl : a.deg+r=a.deg+r)=0
  cases a with
  | nil =>
      let n := (Walk.nil (L:=L) x).deg+r
      have h : 0+r=n := rfl
      have he := H.nil h
      rw [rawCoeff31_zero (M:=B)] at he
      have hx := congrArg (fun a : MatrixDegree31 L n => a x x) he.symm
      change (matrixDiag31 L (fun a => rawCoeff31 f (Walk.nil (L:=L) a) h)) x x =
        (0 : (L.hom x x).X n) at hx
      rw [matrixDiag31_self] at hx
      exact hx
  | cons b a => exact H.cons_zero_at b a

variable {A : Type (max u v w)} {g₀ : A → ℤ} {D : RawDG k g₀}

theorem finiteRawDiff31_square_of_frame (N : Frame D (matrixAlgebra31 L))
    (f : RawTerms31 L r) (hf : Multilinear (rawCoeff31 f)) :
    rawDiff31 L (r+1) (rawDiff31 L r f) = 0 := by
  obtain ⟨p,rfl⟩ : ∃ p : ℤ, r=p+1 := ⟨r-1,by omega⟩
  let F : RawTerms31 B (p+1) := rawOfTerms31 (matrixExtendTerms31 (rawCoeff31 f))
  have eAt {x y : Unit} {n : ℤ} (a : Walk B x y) (h : a.deg+(p+1)=n) :
      rawCoeff31 F a h = matrixExtendTerms31 (rawCoeff31 f) a h := by
    subst n
    rfl
  have hext : Multilinear (matrixExtendTerms31 (rawCoeff31 f)) :=
    matrixExtendTerms31_multilinear (r:=p+1) hf
  have hF : Multilinear (rawCoeff31 F) := by
    intro a b c d q n v u h
    obtain ⟨M,hM⟩ := hext (p:=q) (n:=n) v u h
    exact ⟨M,fun z => (eAt (v.append (.cons z u)) (by rw [deg_append,deg_cons]; exact h)).trans (hM z)⟩
  have H : MatrixFits31 (rawCoeff31 f) (rawCoeff31 F) := by
    have hk := matrixExtend31_fits hf
    constructor
    · intro n h
      exact (eAt (.nil ()) h).trans (hk.nil h)
    · intro x y z q n b a h
      exact (eAt (matrixWalk31 (.cons b a)) (by rw [matrixWalk31_deg]; exact h)).trans (hk.cons b a h)
  have h₂ := MatrixFits31.rawDiff (MatrixFits31.rawDiff H)
  rw [singletonRawDiff31_square_frame N F hF] at h₂
  exact h₂.left_zero

#print axioms rawCoeff31_zero
#print axioms MatrixFits31.cons_zero_at
#print axioms MatrixFits31.left_zero
#print axioms finiteRawDiff31_square_of_frame
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
