import HigherReconstruction.HHBarCharDGCornerBase

noncomputable section
namespace HigherReconstruction.Characteristic.Corner
open DiagonalTower DiagonalDGA DiagonalWeights DiagonalTensor DiagonalEnriched
universe u v
variable {k : Type u} [Field k] {B C : DiagonalDGA.Algebra.{u,v} k}
  {i j n r s : ℤ}
set_option maxHeartbeats 500000

namespace Idem
variable (P : Idem B)

theorem mem (x : B.c.X n) : P.left n (P.right n x) ∈ P.part n := by
  change B.m _ P.e (B.m _ P.e (B.m _ x P.e)) = _ ∧ B.m _ (B.m _ P.e (B.m _ x P.e)) P.e = _
  constructor
  · rw [← assoc (zero_add 0) (zero_add n) (zero_add n) (zero_add n),P.sq]
    rfl
  · rw [assoc (zero_add n) (add_zero n) (add_zero n) (zero_add n),
        assoc (add_zero n) (add_zero n) (zero_add 0) (add_zero n),P.sq]
    rfl

def embed : Chain P.c B.c where
  app n := (P.part n).subtype
  comm _ _ := rfl

def project : Chain B.c P.c where
  app n := ((P.left n).comp (P.right n)).codRestrict _ (fun x => P.mem x)
  comm n x := Subtype.ext (by
    change B.c.d n (P.left n (P.right n x)) = P.left (n+1) (P.right (n+1) _)
    rw [P.left_d,P.right_d])

theorem retract (x : P.c.X n) : P.project.app n (P.embed.app n x) = x := by
  apply Subtype.ext
  change P.left n (P.right n x.val) = x.val
  rw [x.property.2,x.property.1]

variable (f : Morphism (RingHom.id k) B C)
def image : Idem C where
  e := f.f.app 0 P.e
  d := by
    change (forget (RingHom.id k) C.c).d 0 (f.f.app 0 P.e) = 0
    rw [f.f.comm,P.d,map_zero]
  sq := by rw [← f.mul,P.sq]

theorem left_image (x : B.c.X n) :
    (P.image f).left n (f.f.app n x) = f.f.app n (P.left n x) :=
  (f.mul (zero_add n) _ _).symm
theorem right_image (x : B.c.X n) :
    (P.image f).right n (f.f.app n x) = f.f.app n (P.right n x) :=
  (f.mul (add_zero n) _ _).symm

theorem image_mem (x : B.c.X n) (hx : x ∈ P.part n) :
    f.f.app n x ∈ (P.image f).part n :=
  ⟨by rw [P.left_image,hx.1], by rw [P.right_image,hx.2]⟩

def induced : Morphism (RingHom.id k) P.algebra (P.image f).algebra where
  f := {
    app n := {
      toFun x := ⟨_,P.image_mem f x.val x.property⟩
      map_add' x y := Subtype.ext (map_add (f.f.app n) x.val y.val)
      map_smul' a x := Subtype.ext (map_smul (f.f.app n) a x.val) }
    comm n x := Subtype.ext (f.f.comm n x.val) }
  one := rfl
  mul e x y := Subtype.ext (f.mul e x.val y.val)

theorem natural (x : B.c.X n) :
    (P.induced f).f.app n (P.project.app n x) = (P.image f).project.app n (f.f.app n x) := by
  apply Subtype.ext
  change f.f.app n (P.left n (P.right n x)) = (P.image f).left n ((P.image f).right n _)
  rw [P.right_image,P.left_image]

#print axioms induced
#print axioms natural
end Idem


end HigherReconstruction.Characteristic.Corner
