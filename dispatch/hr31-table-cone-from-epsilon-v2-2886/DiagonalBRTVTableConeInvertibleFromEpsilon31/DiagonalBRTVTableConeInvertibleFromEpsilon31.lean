import HigherReconstruction.DiagonalBRTVAdmit
import HigherReconstruction.DiagonalBRTVIdentity
import HigherReconstruction.DiagonalAcyclic

/-! Noncircular converse to the represented-cone contraction result.
A genuine contraction of the actual cone object detects invertibility
of the very same closed arrow, using all degrees of its Yoneda cone. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalTower (Quasi)
open DiagonalClasses (onH onH_bij)
open DiagonalEnriched (Acyclic acyclic_iff_cone twist_zero)
universe u v w
variable {k : Type u} [Field k] {O : Type w}
variable {L : Table.{u,v,w} k O} {X Y Z : O}
set_option maxRecDepth 4700

theorem homAcyclic_of_identityBoundary31 (W : O)
    (ε : (L.hom Z Z).X (-1)) (he : (L.hom Z Z).d (-1) ε = L.id Z) :
    Acyclic (L.hom W Z) := by
  intro n x hx
  refine ⟨L.m (show (-1 : ℤ) + (n + 1) = n by omega) ε x, ?_⟩
  rw [L.leibniz, he, hx, map_zero, twist_zero, add_zero]
  exact (L.unit x).1

namespace Test
variable (c : L.Test X Y Z)

theorem postQuasi_of_coneIdentityBoundary31 (hc : c.represents)
    (ε : (L.hom Z Z).X (-1)) (he : (L.hom Z Z).d (-1) ε = L.id Z) (W : O) :
    Quasi (post W c.f) :=
  (acyclic_iff_cone (post W c.f)).mp
    ((homAcyclic_of_identityBoundary31 (L:=L) W ε he).pull (c.check W) (hc W))

theorem invertible_of_coneIdentityBoundary31 (hc : c.represents)
    (ε : (L.hom Z Z).X (-1)) (he : (L.hom Z Z).d (-1) ε = L.id Z) :
    L.Invertible (degreeZero c.f) := by
  let e := zero_add (0 : ℤ)
  let f : L.Hom X Y 0 := degreeZero c.f
  let q (W : O) := c.postQuasi_of_coneIdentityBoundary31 hc ε he W
  obtain ⟨g,hg⟩ := (onH_bij _ (q Y) 0).surjective (L.ident Y)
  have hg' : L.comp e f g = L.ident Y := (postH (W:=Y) c.f g).symm.trans hg
  refine ⟨g, ?_, hg'⟩
  apply (onH_bij _ (q X) 0).injective
  calc
    _ = L.comp e f (L.comp e g f) := postH (W:=X) c.f _
    _ = L.comp e (L.comp e f g) f := (L.reassocH e e e e f g f).symm
    _ = L.comp e (L.ident Y) f := congrArg (fun z => L.comp e z f) hg'
    _ = f := (unitH f).1
    _ = L.comp e f (L.ident X) := (unitH f).2.symm
    _ = _ := (postH (W:=X) c.f (L.ident X)).symm

#print axioms homAcyclic_of_identityBoundary31
#print axioms postQuasi_of_coneIdentityBoundary31
#print axioms invertible_of_coneIdentityBoundary31
end Test
end HigherReconstruction.PointRecovery.Morita.Table
end
