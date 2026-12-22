import HigherReconstruction.DiagonalEnhancementCenter
import HigherReconstruction.DiagonalBRTVIdentity

/-! Same-arrow H⁰ transport obtained from actual invertible
augmentations and the chain maps of a given dg embedding. It is not
an arbitrary identification of the two H⁰ Hom spaces. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalTower
open DiagonalClasses (onH)
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable {B C X Y : S} {U V : T}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300

namespace Match

/-- Pre/post-composition with the given invertible endpoint classes.
Both linear equivalences come from actual chain quasi-isomorphisms. -/
def hzeroTransport31 (a : L.Match B X) (b : L.Match C Y) :
    L.Hom B C 0 ≃ₗ[k] L.Hom X Y 0 :=
  (DiagonalClasses.iso (post B b.f) (b.post_quasi B) 0).trans
    (DiagonalClasses.iso (pre Y a.g) (a.rev.pre_quasi Y) 0)

theorem hzeroTransport_apply31 (a : L.Match B X) (b : L.Match C Y)
    (f : L.Hom B C 0) :
    hzeroTransport31 a b f =
      L.comp (zero_add (0:ℤ))
        (L.comp (zero_add (0:ℤ)) (degreeZero b.f) f) (degreeZero a.g) := by
  change onH (pre Y a.g) 0 (onH (post B b.f) 0 f) = _
  rw [preH,postH]

/-- A genuine augmentation square determines the transported arrow. -/
theorem hzeroTransport_square31 (a : L.Match B X) (b : L.Match C Y)
    (f : L.Hom B C 0) (g : L.Hom X Y 0)
    (h : L.comp (zero_add (0:ℤ)) (degreeZero b.f) f =
      L.comp (zero_add (0:ℤ)) g (degreeZero a.f)) : hzeroTransport31 a b f = g := by
  rw [hzeroTransport_apply31,h,
    L.reassocH (zero_add (0:ℤ)) (zero_add (0:ℤ)) (zero_add (0:ℤ)) (zero_add (0:ℤ)),
    a.fg,(unitH g).2]

#print axioms hzeroTransport31
#print axioms hzeroTransport_apply31
#print axioms hzeroTransport_square31
end Match

namespace Embedding
variable (F : L.Embedding M)

/-- Back-project along the two actual augmentations, then apply the
degree-zero map of the specified dg embedding. -/
def augmentationHZero31 (a : L.Match B X) (b : L.Match C Y) :
    L.Hom X Y 0 ≃ₗ[k] M.Hom (F.obj B) (F.obj C) 0 :=
  (Match.hzeroTransport31 a b).symm.trans (F.mapH B C)

theorem augmentationHZero_square31 (a : L.Match B X) (b : L.Match C Y)
    (f : L.Hom B C 0) (g : L.Hom X Y 0)
    (h : L.comp (zero_add (0:ℤ)) (degreeZero b.f) f =
      L.comp (zero_add (0:ℤ)) g (degreeZero a.f)) :
    augmentationHZero31 F a b g = F.mapH B C f := by
  have e : (Match.hzeroTransport31 a b).symm g = f :=
    (Match.hzeroTransport31 a b).injective
      (((Match.hzeroTransport31 a b).apply_symm_apply g).trans
        (Match.hzeroTransport_square31 a b f g h).symm)
  exact congrArg (F.mapH B C) e

/-- Optional exact matching of the literal coordinates in which the
actual fold evaluates. The right-hand side is that very literal
cycle's class, not a morphism chosen by Hom-space dimension. -/
theorem augmentationHZero_literal31 (a : L.Match B X) (b : L.Match C Y)
    (p : M.Match (F.obj B) U) (q : M.Match (F.obj C) V)
    (f : L.Hom B C 0) (g : L.Hom X Y 0) (x : M.ZMap U V 0)
    (h : L.comp (zero_add (0:ℤ)) (degreeZero b.f) f =
      L.comp (zero_add (0:ℤ)) g (degreeZero a.f))
    (hf : Match.hzeroTransport31 p q (F.mapH B C f) = degreeZero x) :
    ((augmentationHZero31 F a b).trans (Match.hzeroTransport31 p q)) g = degreeZero x := by
  change Match.hzeroTransport31 p q (augmentationHZero31 F a b g) = _
  rw [augmentationHZero_square31 F a b f g h]
  exact hf

#print axioms augmentationHZero31
#print axioms augmentationHZero_square31
#print axioms augmentationHZero_literal31
end Embedding
end HigherReconstruction.PointRecovery.Morita.Table
end
