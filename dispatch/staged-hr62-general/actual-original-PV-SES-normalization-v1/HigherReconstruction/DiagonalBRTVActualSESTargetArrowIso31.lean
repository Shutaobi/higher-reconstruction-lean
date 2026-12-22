import HigherReconstruction.DiagonalBRTVTableConeInvertibleFromEpsilon31
import HigherReconstruction.DiagonalTransportTower

/-! In an actual represented Yoneda triangle, if its first object is
contracted, the second actual arrow is invertible. Work via the
specified cone map W -> target, not through a separately chosen
equivalent cone or an assumed isomorphism on H0. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalTower (Chain Cochain Quasi)
open DiagonalTriangle (mappingCone)
open DiagonalEnriched (Acyclic)
open DiagonalClasses (onH onH_bij)
universe u v w
variable {k : Type u} [Field k]
set_option maxRecDepth 4700

private theorem chain_ext_app31 {C D : Cochain.{u,v} k} {f g : Chain C D}
    (h : f.app = g.app) : f = g := by
  cases f with
  | mk fa fc =>
    cases g with
    | mk ga gc =>
      change fa = ga at h
      subst ga
      rfl

section ConeInclusion
variable {C D : Cochain.{u,v} k} (f : Chain C D)

def actualConeTargetIn31 : Chain D (mappingCone f) where
  app _ := LinearMap.inl _ _ _
  comm n x := by
    apply Prod.ext
    · change D.d n x + f.app (n+1) 0 = D.d n x
      rw [map_zero,add_zero]
    · change -(C.d (n+1) 0) = 0
      rw [map_zero,neg_zero]

theorem actualConeTargetIn_quasi31 (hC : Acyclic C) : Quasi (actualConeTargetIn31 f) := by
  constructor
  · intro n z hz
    have h₁ : D.d (n+1) z.1 + f.app (n+1+1) z.2 = 0 := congrArg Prod.fst hz
    have h₂ : -(C.d (n+1+1) z.2) = 0 := congrArg Prod.snd hz
    obtain ⟨v,hv⟩ := hC (n+1) z.2 (neg_eq_zero.mp h₂)
    refine ⟨z.1 + f.app (n+1) v, ?_, (0,-v), Prod.ext ?_ ?_⟩
    · rw [map_add,f.comm,hv,h₁]
    · change z.1 + f.app (n+1) v + (D.d n 0 + f.app (n+1) (-v)) = z.1
      rw [map_zero,zero_add,map_neg,add_neg_cancel_right]
    · change 0 + (-(C.d (n+1) (-v))) = z.2
      rw [zero_add,map_neg,neg_neg,hv]
  · intro n x _
    rintro ⟨v,hv⟩
    have h₀ : -(C.d (n+1) v.2) = 0 := congrArg Prod.snd hv
    obtain ⟨u,hu⟩ := hC n v.2 (neg_eq_zero.mp h₀)
    refine ⟨v.1 + f.app n u,?_⟩
    rw [map_add,f.comm,hu]
    exact congrArg Prod.fst hv
end ConeInclusion

variable {O : Type w} {L : Table.{u,v,w} k O} {X Y Z : O}

namespace Test
variable (c : L.Test X Y Z)

theorem check_comp_targetIn_eq_post31 (W : O) :
    (c.check W).comp (actualConeTargetIn31 (post W c.f)) = post W c.i := by
  apply chain_ext_app31
  funext n
  apply LinearMap.ext
  intro x
  change L.m (zero_add n) c.i.val x +
    L.m (show (-1:ℤ)+(n+1)=n by omega) c.h 0 = L.m (zero_add n) c.i.val x
  rw [map_zero,add_zero]

theorem postSecondQuasi_of_sourceIdentityBoundary31 (hc : c.represents)
    (ε : (L.hom X X).X (-1)) (he : (L.hom X X).d (-1) ε = L.id X) (W : O) :
    Quasi (post W c.i) := by
  rw [← c.check_comp_targetIn_eq_post31 W]
  exact (hc W).comp (actualConeTargetIn_quasi31 (post W c.f)
    (homAcyclic_of_identityBoundary31 (L:=L) W ε he))

theorem secondInvertible_of_sourceIdentityBoundary31 (hc : c.represents)
    (ε : (L.hom X X).X (-1)) (he : (L.hom X X).d (-1) ε = L.id X) :
    L.Invertible (degreeZero c.i) := by
  let e := zero_add (0 : ℤ)
  let a : L.Hom Y Z 0 := degreeZero c.i
  let q (W : O) := c.postSecondQuasi_of_sourceIdentityBoundary31 hc ε he W
  obtain ⟨g,hg⟩ := (onH_bij _ (q Z) 0).surjective (L.ident Z)
  have hg' : L.comp e a g = L.ident Z := (postH (W:=Z) c.i g).symm.trans hg
  refine ⟨g, ?_, hg'⟩
  apply (onH_bij _ (q Y) 0).injective
  calc
    _ = L.comp e a (L.comp e g a) := postH (W:=Y) c.i _
    _ = L.comp e (L.comp e a g) a := (L.reassocH e e e e a g a).symm
    _ = L.comp e (L.ident Z) a := congrArg (fun z => L.comp e z a) hg'
    _ = a := (unitH a).1
    _ = L.comp e a (L.ident Y) := (unitH a).2.symm
    _ = _ := (postH (W:=Y) c.i (L.ident Y)).symm

#print axioms actualConeTargetIn_quasi31
#print axioms check_comp_targetIn_eq_post31
#print axioms postSecondQuasi_of_sourceIdentityBoundary31
#print axioms secondInvertible_of_sourceIdentityBoundary31
end Test
end HigherReconstruction.PointRecovery.Morita.Table
end
