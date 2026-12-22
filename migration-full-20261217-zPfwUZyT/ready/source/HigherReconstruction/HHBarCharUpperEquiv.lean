import HigherReconstruction.HHBarCharUpperShift

noncomputable section
namespace HigherReconstruction
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalRect DiagonalEnriched
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 480000

namespace Characteristic.Upper

structure Inverse (f : Ar U V 0) (g : Ar V U 0) : Prop where
  df : (H U V).d 0 f = 0
  dg : (H V U).d 0 g = 0
  gf : op (zero_add 0) g f - idP U ∈ boundaries (H U U) 0
  fg : op (zero_add 0) f g - idP V ∈ boundaries (H V V) 0

def toward (f : Ar U V i) : Ar U (V.shift i) 0 :=
  ⟨f.val, by
    intro m v h
    rw [add_zero]
    exact f.property m v h⟩

def away (e : i+j=0) (g : Ar V U j) : Ar (V.shift i) U 0 :=
  ⟨g.val, by
    intro m v h
    have a := g.property (m+i) v h
    rw [add_assoc,e] at a
    exact a⟩

theorem toward_d (f : Ar U V i) (h : (H U V).d i f = 0) :
    (H U (V.shift i)).d 0 (toward f) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have d := congrArg (fun z : Ar U V (i+1) => z.val v) h
  dsimp only at d
  rw [hom_apply] at d ⊢
  change _ - _ = 0 at d
  change (twist i V.obj.D) (f.val v) - f.val (U.obj.D v) = 0
  rw [DiagonalDual.twist_apply, sub_eq_zero.mp d]
  unfold twist
  split <;> simp

theorem away_d (e : i+j=0) (g : Ar V U j) (h : (H V U).d j g = 0) :
    (H (V.shift i) U).d 0 (away e g) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have d := congrArg (fun z : Ar V U (j+1) => z.val v) h
  dsimp only at d
  rw [hom_apply] at d ⊢
  change _ - _ = 0 at d
  change U.obj.D (g.val v) - g.val ((twist i V.obj.D) v) = 0
  rw [sub_eq_zero.mp d]
  unfold twist
  split <;> split <;> first | omega | simp

theorem shifted (e : i+j=0) (f : Ar U V i) (g : Ar V U j)
    (hf : (H U V).d i f = 0) (hg : (H V U).d j g = 0)
    (gf : op (show j+i=0 by omega) g f - idP U ∈ boundaries (H U U) 0)
    (fg : op e f g - idP V ∈ boundaries (H V V) 0) :
    Inverse (toward f) (away e g) := by
  refine ⟨toward_d f hf,away_d e g hg,gf,?_⟩
  have h := boundary_map (shiftIn V i) _ fg
  change raise V i 0 (sign (A:=A) (i*0) _ _) ∈ _ at h
  rw [mul_zero,sign_eval] at h
  exact h

#print axioms shifted


end Characteristic.Upper
end HigherReconstruction
