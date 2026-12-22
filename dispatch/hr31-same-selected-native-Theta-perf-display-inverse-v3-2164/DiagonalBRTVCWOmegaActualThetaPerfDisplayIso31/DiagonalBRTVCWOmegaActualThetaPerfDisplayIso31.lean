import HigherReconstruction.DiagonalBRTVCWOmegaActualThetaPerfUniqueness31

/-! Display an actual qPerf isomorphism at its original native
labels using the established Θ factorization isomorphism.
Transport the endpoints by its components, rather than forcing
large localization terms to reduce definitionally. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh
open BoundedSingularHom (CW73FirstDerivedHomInvariant31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

def actualThetaPerfFacIso31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    ((qAc R ⋙ qPerf31 R) ⋙ nativeThetaHZeroAfterPerf31 k hCW) ≅ nativeThetaHZeroFunctor31 k :=
  eqToIso (nativeThetaHZero_afterPerf_fac31 k hCW)

def actualThetaPerfDisplayIso31 (hCW : CW73FirstDerivedHomInvariant31 k R) (A B : BoundedCoh R)
    (e : ((qPerf31 R).obj ((qAc R).obj A)) ≅ ((qPerf31 R).obj ((qAc R).obj B))) :
    (nativeThetaHZeroFunctor31 k).obj A ≅ (nativeThetaHZeroFunctor31 k).obj B :=
  let G := nativeThetaHZeroAfterPerf31 k hCW
  let η := actualThetaPerfFacIso31 k hCW
  (((η.app A).symm.trans (G.mapIso e)).trans (η.app B))

theorem actualThetaPerfDisplayIso_hom31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    {A B : BoundedCoh R}
    (e : ((qPerf31 R).obj ((qAc R).obj A)) ≅ ((qPerf31 R).obj ((qAc R).obj B)))
    (f : A ⟶ B) (h : e.hom = (qPerf31 R).map ((qAc R).map f)) :
    (actualThetaPerfDisplayIso31 k hCW A B e).hom = (nativeThetaHZeroFunctor31 k).map f := by
  let G := nativeThetaHZeroAfterPerf31 k hCW
  let η := actualThetaPerfFacIso31 k hCW
  change ((η.app A).inv ≫ G.map e.hom) ≫ (η.app B).hom = _
  rw [h,Category.assoc]
  have hn := η.hom.naturality f
  change G.map ((qPerf31 R).map ((qAc R).map f)) ≫ (η.app B).hom =
    (η.app A).hom ≫ (nativeThetaHZeroFunctor31 k).map f at hn
  rw [hn,← Category.assoc,Iso.inv_hom_id,Category.id_comp]

#print axioms actualThetaPerfDisplayIso31
#print axioms actualThetaPerfDisplayIso_hom31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
