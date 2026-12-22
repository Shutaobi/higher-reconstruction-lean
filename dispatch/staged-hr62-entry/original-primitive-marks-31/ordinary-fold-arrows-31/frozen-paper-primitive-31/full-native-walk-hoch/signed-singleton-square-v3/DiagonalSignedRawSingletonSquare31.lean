import HigherReconstruction.DiagonalWalkRawDiff31
import HigherReconstruction.DiagonalSignedDefect

/-! The actual raw signed differential squares to zero on any framed
singleton and all multilinear inputs. The comparison is at the level of
the original defect itself, with its negative sign, not merely closedness. -/

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered Table.Walk
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
variable {U : DiagonalDGA.Algebra.{u,max u v} k}
variable (N : Frame D U)
variable {p : ℤ}
local notation "B" => (Table.single U)
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 125000

theorem conv_scale_right31 (c : k) (F G : Co k A) :
    conv D F (c • G) = c • conv D F G := by
  rw [conv,conv,TensorProduct.map_smul_right,LinearMap.smul_comp,LinearMap.comp_smul]

theorem defect_scale31 (c : k) (F : Co k A) :
    Ordered.defect D p (c • F) = c • Ordered.defect D p F := by
  simp only [Ordered.defect,LinearMap.smul_comp,LinearMap.comp_smul,conv_scale,conv_scale_right31,
    smul_sub,smul_add,smul_comm (koszulSign k (p+1)) c]

theorem defect_negative31 (F : Co k A) : Ordered.defect D p (-F) = -Ordered.defect D p F := by
  have h₁ : (-1:k) • F = -F := neg_one_smul k F
  have h₂ : (-1:k) • Ordered.defect D p F = -Ordered.defect D p F := neg_one_smul k (Ordered.defect D p F)
  exact ((congrArg (Ordered.defect D p) h₁.symm).trans (defect_scale31 (D:=D) (p:=p) (-1:k) F)).trans h₂

theorem defect_square31 {F : Co k A} (hF : Weight g p F) :
    Ordered.defect D (p+1) (Ordered.defect D p F) = 0 := by
  obtain ⟨Z,hz,rfl⟩ := Ordered.expand_symbol hF
  rw [Ordered.defect_symbol D hz,Ordered.defect_symbol D (D.bar.diff_form hz),
    D.bar.diff_square,LinearMap.comp_zero]

theorem Reads.rawDiff31 {f : RawTerms31 B (p+1)} {F : Co k A}
    (hF : Reads N (rawCoeff31 f) F) :
    Reads (p:=p+1) N (rawCoeff31 (rawDiff31 B (p+1) f)) (-Ordered.defect D p F) := by
  intro x y n a h
  have he : a.deg+(p+1)+1=n := by omega
  cases he
  calc
    _ = N.encode _
        (((B).hom x y).d (a.deg+(p+1)) (rawCoeff31 f a rfl) - rhs (rawCoeff31 f) a rfl) :=
      congrArg (N.encode _) (rawDiff31_read a rfl f)
    _ = -N.encode _
        (rhs (rawCoeff31 f) a rfl - ((B).hom x y).d (a.deg+(p+1)) (rawCoeff31 f a rfl)) := by
      rw [← map_neg,neg_sub]
    _ = _ := congrArg Neg.neg (hF.defect a rfl)

include N in
theorem singletonRawDiff31_square_frame (f : RawTerms31 B (p+1))
    (hf : Multilinear (rawCoeff31 f)) :
    rawDiff31 B ((p+1)+1) (rawDiff31 B (p+1) f) = 0 := by
  let F := expand N (rawCoeff31 f)
  have hF : Weight g p F := weight N (rawCoeff31 f)
  have h₀ : Reads N (rawCoeff31 f) F := expands N (rawCoeff31 f) hf
  have h₁ : Reads (p:=p+1) N (rawCoeff31 (rawDiff31 B (p+1) f)) (-Ordered.defect D p F) := by
    intro x y n a h
    exact Reads.rawDiff31 (p:=p) N (f:=f) (F:=F) h₀ a h
  have h₂ : Reads (p:=p+1+1) N (rawCoeff31 (rawDiff31 B (p+1+1) (rawDiff31 B (p+1) f)))
      (-Ordered.defect D (p+1) (-Ordered.defect D p F)) := by
    intro x y n a h
    exact Reads.rawDiff31 (p:=p+1) N (f:=rawDiff31 B (p+1) f) (F:=-Ordered.defect D p F) h₁ a h
  rw [defect_negative31,defect_square31 hF,neg_zero,neg_zero] at h₂
  funext x y a
  apply N.injective (a.deg+((p+1)+1+1))
  exact (h₂ a rfl).trans (map_zero _).symm

#print axioms conv_scale_right31
#print axioms defect_scale31
#print axioms defect_square31
#print axioms Reads.rawDiff31
#print axioms singletonRawDiff31_square_frame
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
