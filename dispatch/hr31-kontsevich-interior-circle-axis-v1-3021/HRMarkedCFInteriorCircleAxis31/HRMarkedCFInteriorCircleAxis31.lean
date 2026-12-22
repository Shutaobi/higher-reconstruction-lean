import HigherReconstruction.HRMarkedCFInteriorRotate31

/-! Kontsevich's genuine interior configuration slice, for the two
chosen labels of the actual first edge.  Centering one point and
normalizing the separation leaves its full circle direction.  The
remaining slice fixes the second point at (1,0). -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open scoped Classical
universe z
variable {K : Type z} [Field K] {r : ℕ} {i j : Vertices r}
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 145000

abbrev CFInteriorCircle31 (K : Type z) [Field K] := {u : K × K // radius u = 1}

@[ext] structure CFInteriorUnitFibre31 (K : Type z) [Field K] {r : ℕ} (i j : Vertices r) where
  points : Fibre K r
  atOrigin : points.val i = 0
  atCircle : radius (points.val j) = 1

@[ext] structure CFInteriorAxisFibre31 (K : Type z) [Field K] {r : ℕ} (i j : Vertices r) where
  points : Fibre K r
  atOrigin : points.val i = 0
  atOne : points.val j = (1,0)

theorem cfRotate_zero31 (u : K × K) : cfRotate31 u 0 = 0 := by
  simp [cfRotate31]

theorem cfRotate_one31 (u : K × K) : cfRotate31 u (1,0) = u := by
  apply Prod.ext <;> simp [cfRotate31]

theorem cfRotate_barRadius31 (u : K × K) : radius (bar u) = radius u := by
  simp only [radius,bar,neg_mul_neg]

theorem cfRotate_barSelf31 (u : K × K) (hu : radius u = 1) :
    cfRotate31 (bar u) u = (1,0) := by
  apply Prod.ext
  · change u.1*u.1 - (-u.2)*u.2 = 1
    rw [neg_mul,sub_neg_eq_add]
    exact hu
  · change (-u.2)*u.1+u.1*u.2=0
    ring

theorem cfRotate_rightInverse31 (u x : K × K) (hu : radius u = 1) :
    cfRotate31 u (cfRotate31 (bar u) x) = x := by
  have hb : radius (bar u) = 1 := (cfRotate_barRadius31 u).trans hu
  have h := cfRotate_inverse31 (bar u) x hb
  have e : bar (bar u) = u := Prod.ext rfl (neg_neg _)
  rw [e] at h
  exact h

theorem cfRotateUnit_injective31 (u : K × K) (hu : radius u = 1) :
    Function.Injective (cfRotate31 u) :=
  Function.LeftInverse.injective
    (show Function.LeftInverse (cfRotate31 (bar u)) (cfRotate31 u) from fun x => cfRotate_inverse31 u x hu)

def cfInteriorRestoreCircle31 (u : CFInteriorCircle31 K) (X : CFInteriorAxisFibre31 K i j) :
    CFInteriorUnitFibre31 K i j where
  points := ⟨fun l => cfRotate31 u.val (X.points.val l),
    fun _ _ h => X.points.property (cfRotateUnit_injective31 u.val u.property h)⟩
  atOrigin := by
    change cfRotate31 u.val (X.points.val i) = 0
    rw [X.atOrigin,cfRotate_zero31]
  atCircle := by
    change radius (cfRotate31 u.val (X.points.val j)) = 1
    rw [X.atOne,cfRotate_one31,u.property]

def cfInteriorRemoveCircle31 (X : CFInteriorUnitFibre31 K i j) : CFInteriorAxisFibre31 K i j where
  points := ⟨fun l => cfRotate31 (bar (X.points.val j)) (X.points.val l),
    fun _ _ h => X.points.property
      (cfRotateUnit_injective31 (bar (X.points.val j)) ((cfRotate_barRadius31 _).trans X.atCircle) h)⟩
  atOrigin := by
    change cfRotate31 (bar (X.points.val j)) (X.points.val i) = 0
    rw [X.atOrigin,cfRotate_zero31]
  atOne := cfRotate_barSelf31 _ X.atCircle

def cfInteriorCircleAxisEquiv31 :
    CFInteriorUnitFibre31 K i j ≃ CFInteriorCircle31 K × CFInteriorAxisFibre31 K i j where
  toFun X := (⟨X.points.val j,X.atCircle⟩,cfInteriorRemoveCircle31 X)
  invFun X := cfInteriorRestoreCircle31 X.1 X.2
  left_inv X := by
    apply CFInteriorUnitFibre31.ext
    apply Subtype.ext
    funext l
    exact cfRotate_rightInverse31 (X.points.val j) (X.points.val l) X.atCircle
  right_inv Y := by
    rcases Y with ⟨u,X⟩
    apply Prod.ext
    · apply Subtype.ext
      change cfRotate31 u.val (X.points.val j) = u.val
      rw [X.atOne,cfRotate_one31]
    · apply CFInteriorAxisFibre31.ext
      apply Subtype.ext
      funext l
      change cfRotate31 (bar (cfRotate31 u.val (X.points.val j))) (cfRotate31 u.val (X.points.val l)) =
        X.points.val l
      rw [X.atOne,cfRotate_one31]
      exact cfRotate_inverse31 u.val (X.points.val l) u.property

#print axioms cfRotateUnit_injective31
#print axioms cfInteriorCircleAxisEquiv31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
