import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocBoundedTripleRead31
import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocSignedTriple31

/-! The two native three-cut terms agree after exactly the original
cochain degree/arity/target-stage change of indices. No
isomorphism of different chosen mathematical objects is invented. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move move_comp)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C D : BoundedCoh R}

theorem cupTripleOutRebase31 (r s q : ℤ) (p m l t uₒ v : ℕ) (i : ℤ) :
    idx ((r+s)+q) ((p+m)+l) ((t+uₒ)+v) i =
      idx (r+(s+q)) (p+(m+l)) (t+(uₒ+v)) i :=
  (cupTripleLeftOut31 r s q p m l t uₒ v i).symm.trans (cupTripleRightOut31 r s q p m l t uₒ v i)

theorem boundedCupTriple_assoc_apply31 (r s q : ℤ) (p m l t uₒ v : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (c : Carrier k C D v q) (i : ℤ)
    (x : stage k (A.term i) (p+(m+l))) :
    arityCast31 k (D.term (idx (r+(s+q)) (p+(m+l)) (t+(uₒ+v)) i)) (Nat.add_assoc t uₒ v)
      (move k D ((t+uₒ)+v) (cupTripleOutRebase31 r s q p m l t uₒ v i)
        (boundedCupTripleLeft31 k r s q p m l t uₒ v a b c i
          (arityCast31 k (A.term i) (Nat.add_assoc p m l).symm x))) =
    boundedCupTripleRight31 k r s q p m l t uₒ v a b c i x := by
  let e := cupTripleLeftOut31 r s q p m l t uₒ v i
  let ee := cupTripleOutRebase31 r s q p m l t uₒ v i
  let E := cupTripleRightOut31 r s q p m l t uₒ v i
  let et := Nat.add_assoc t uₒ v
  let f := a p i
  let g := b m (idx r p t i)
  let h := c l (idx s m uₒ (idx r p t i))
  let z := cupRow31 k (r+s) q (cupRow31 k r s f g) h
    (arityCast31 k (A.term i) (Nat.add_assoc p m l).symm x)
  have hc : move k D ((t+uₒ)+v) ee (move k D ((t+uₒ)+v) e z) = move k D ((t+uₒ)+v) E z :=
    move_comp k D ((t+uₒ)+v) e ee z
  have hv : arityCast31 k (D.term (idx (r+(s+q)) (p+(m+l)) (t+(uₒ+v)) i)) et
        (move k D ((t+uₒ)+v) E z) =
      move k D (t+(uₒ+v)) E
        (arityCast31 k (D.term (idx q l v (idx s m uₒ (idx r p t i)))) et z) :=
    omegaObjCast_arityCast31 k D E et z
  rw [boundedCupTripleLeft_read31,boundedCupTripleRight_read31]
  change arityCast31 k (D.term (idx (r+(s+q)) (p+(m+l)) (t+(uₒ+v)) i)) et
    (move k D ((t+uₒ)+v) ee (move k D ((t+uₒ)+v) e z)) =
      move k D (t+(uₒ+v)) E (cupRow31 k r (s+q) f (cupRow31 k s q g h) x)
  rw [hc,hv]
  exact congrArg (move k D (t+(uₒ+v)) E) (cupRow_assoc31 k r s q f g h x)

#print axioms boundedCupTriple_assoc_apply31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
