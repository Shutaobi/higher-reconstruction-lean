import HigherReconstruction.DiagonalBRTVBoundedNativeCone31
import HigherReconstruction.DiagonalBRTVNativeBoundedShiftOne31

/-!
The literal cone on the target inclusion Y → Cone(f) retracts by
a true chain homotopy onto the signed shift of the source of f.
This proof keeps the exact native triples (b,a,c).
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeCone31
open DiagonalTower (Chain Quasi)
universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}
variable (f : Homogeneous A B 0) (hf : delta 0 f = 0)

private abbrev TargetInConeTerm31 (A B : BoundedCoh R) (i : ℤ) :=
  (B.cochain.X i × A.cochain.X (i+1)) × B.cochain.X (i+1)

private abbrev headApp31 (f : Homogeneous A B 0) (i : ℤ) :
    A.cochain.X i →ₗ[R] B.cochain.X i := f i

def targetInCone31 : BoundedCoh R :=
  cone (targetIn f hf) (targetIn_closed f hf)

theorem targetInCone31_d (i : ℤ) (b : B.cochain.X i)
    (a : A.cochain.X (i+1)) (c : B.cochain.X (i+1)) :
    (targetInCone31 f hf).cochain.d i ((b,a),c) =
      ((B.cochain.d i b + headApp31 f (i+1) a + c, -A.cochain.d (i+1) a), -B.cochain.d (i+1) c) := by
  change ((B.cochain.d i b + headApp31 f (i+1) a + c, -A.cochain.d (i+1) a + 0), -B.cochain.d (i+1) c) = _
  rw [add_zero]

def targetInCone31_project : Chain (targetInCone31 f hf).cochain (shiftOne31 A).cochain where
  app i := (LinearMap.snd R (B.cochain.X i) (A.cochain.X (i+1))).comp
    (LinearMap.fst R (B.cochain.X i × A.cochain.X (i+1)) (B.cochain.X (i+1)))
  comm i := by
    rintro ⟨⟨b,a⟩,c⟩
    change -A.cochain.d (i+1) a = ((targetInCone31 f hf).cochain.d i ((b,a),c)).1.2
    rw [targetInCone31_d]

def targetInCone31_section : Chain (shiftOne31 A).cochain (targetInCone31 f hf).cochain where
  app i := (((0 : A.cochain.X (i+1) →ₗ[R] B.cochain.X i).prod LinearMap.id)).prod (-(headApp31 f (i+1)))
  comm i a := by
    change (targetInCone31 f hf).cochain.d i ((0,a),-headApp31 f (i+1) a) =
      ((0,-A.cochain.d (i+1) a),-headApp31 f (i+1+1) (-A.cochain.d (i+1) a))
    rw [targetInCone31_d,map_zero,zero_add,add_neg_cancel,
      map_neg (B.cochain.d (i+1)),map_neg (headApp31 f (i+1+1)),neg_neg,neg_neg]
    exact congrArg
      (fun z : B.cochain.X (i+1+1) =>
        (((0 : B.cochain.X (i+1)), -A.cochain.d (i+1) a),z))
      ((delta_zero_iff f).mp hf (i+1) a)

def targetInCone31_homotopy (i : ℤ) :
    (targetInCone31 f hf).cochain.X (i+1) →ₗ[R] (targetInCone31 f hf).cochain.X i :=
  LinearMap.prod 0 ((LinearMap.fst R _ _).comp (LinearMap.fst R _ _))

theorem targetInCone31_contract (i : ℤ) (x : (targetInCone31 f hf).cochain.X (i+1)) :
    (targetInCone31 f hf).cochain.d i (targetInCone31_homotopy f hf i x) +
      targetInCone31_homotopy f hf (i+1) ((targetInCone31 f hf).cochain.d (i+1) x) =
      x - (targetInCone31_section f hf).app (i+1) ((targetInCone31_project f hf).app (i+1) x) := by
  rcases x with ⟨⟨b,a⟩,c⟩
  change @Add.add (TargetInConeTerm31 A B (i+1)) _
      ((targetInCone31 f hf).cochain.d i ((0,0),b))
      ((0,0),((targetInCone31 f hf).cochain.d (i+1) ((b,a),c)).1.1) =
    @Sub.sub (TargetInConeTerm31 A B (i+1)) _
      ((b,a),c) ((0,a),-headApp31 f (i+1+1) a)
  rw [targetInCone31_d,targetInCone31_d]
  apply Prod.ext
  · apply Prod.ext
    · change B.cochain.d i 0 + headApp31 f (i+1) 0 + b + 0 = b - 0
      simp only [map_zero,zero_add,add_zero,sub_zero]
    · change -(A.cochain.d (i+1) 0) + 0 = a-a
      rw [map_zero,neg_zero,add_zero,sub_self]
  · change -B.cochain.d (i+1) b + (B.cochain.d (i+1) b + headApp31 f (i+1+1) a + c) =
      c - (-headApp31 f (i+1+1) a)
    abel

theorem targetInCone31_project_quasi : Quasi (targetInCone31_project f hf) := by
  let P := targetInCone31_project f hf
  let S := targetInCone31_section f hf
  constructor
  · intro n y hy
    refine ⟨S.app (n+1) y,?_,0,?_⟩
    · rw [S.comm,hy,map_zero]
    · change P.app (n+1) (S.app (n+1) y) + (shiftOne31 A).cochain.d n 0 = y
      rw [map_zero,add_zero]
      rfl
  · rintro n x hx ⟨b,hb⟩
    have hs : (targetInCone31 f hf).cochain.d n (S.app n b) =
        S.app (n+1) (P.app (n+1) x) := by
      rw [S.comm,hb]
    have he := targetInCone31_contract f hf n x
    rw [hx,map_zero,add_zero] at he
    refine ⟨targetInCone31_homotopy f hf n x + S.app n b,?_⟩
    rw [map_add,he,hs,sub_add_cancel]

#print axioms targetInCone31_d
#print axioms targetInCone31_contract
#print axioms targetInCone31_project_quasi
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeCone31
end
