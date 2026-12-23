import HigherReconstruction.PaperJoins.Sec078OriginalMarkedPushendFreeIdealGamma

noncomputable section
namespace HigherReconstruction.D5ActualAffine.OriginalCurveMark
open AlgebraicGeometry CategoryTheory
open scoped ModuleCat.Algebra

variable {R : CommRingCat.{0}} {X : Scheme.{0}} (f : X ⟶ Spec R) (T : X.Modules)

/-- The ring map is the actual direct image on endomorphisms evaluated on the
affine base. The comparison in VdB is about this map, not a Morita mate. -/
def originalSectionsEndRing78 :
    CategoryTheory.End T →+* Module.End R ((sections78 f).obj T) := by
  let G := sections78 f
  let u : CategoryTheory.End T → Module.End R (G.obj T) :=
    fun z => (G.map z.asHom).hom
  have hadd (a b : CategoryTheory.End T) : u (a+b) = u a + u b := by
    apply LinearMap.ext
    intro x
    exact (nativeSameFActualModuleDirectImageFunctor_map_app f (a.asHom + b.asHom) ⊤ x).trans
      (congrArg₂ (· + ·)
        (nativeSameFActualModuleDirectImageFunctor_map_app f a.asHom ⊤ x)
        (nativeSameFActualModuleDirectImageFunctor_map_app f b.asHom ⊤ x)).symm
  let au := AddMonoidHom.mk' u hadd
  exact
    { toFun := u
      map_zero' := au.map_zero
      map_add' := hadd
      map_one' := congrArg (fun g : G.obj T ⟶ G.obj T => g.hom) (G.map_id T)
      map_mul' := fun a b => congrArg (fun g : G.obj T ⟶ G.obj T => g.hom)
        (G.map_comp b.asHom a.asHom) }

variable {k : Type} [Field k] [Algebra k R] [Algebra k (CategoryTheory.End T)]

/-- `bij` is precisely the comparison in the proof of VdB, Prop. 3.2.10.
`structural` does not choose an isomorphism: it only reads the declared
k action on actual sections. For an unspecified algebra structure on End(T)
its agreement with the structure map cannot be inferred from ring bijectivity. -/
def originalVdBSectionsEquiv78
    (bij : Function.Bijective (fun z : CategoryTheory.End T => ((sections78 f).map z.asHom).hom))
    (structural : ∀ (c : k) (s : (sections78 f).obj T),
      ((sections78 f).map ((algebraMap k (CategoryTheory.End T) c).asHom)).hom s =
        (algebraMap k (Module.End R ((sections78 f).obj T)) c) s) :
    CategoryTheory.End T ≃ₐ[k] Module.End R ((sections78 f).obj T) := by
  let q : CategoryTheory.End T →ₐ[k] Module.End R ((sections78 f).obj T) :=
    { originalSectionsEndRing78 f T with
      commutes' := fun c => LinearMap.ext (structural c) }
  exact AlgEquiv.ofBijective q bij

theorem originalVdBSectionsEquiv_apply78
    (bij : Function.Bijective (fun z : CategoryTheory.End T => ((sections78 f).map z.asHom).hom))
    (structural : ∀ (c : k) (s : (sections78 f).obj T),
      ((sections78 f).map ((algebraMap k (CategoryTheory.End T) c).asHom)).hom s =
        (algebraMap k (Module.End R ((sections78 f).obj T)) c) s)
    (z : CategoryTheory.End T) :
    originalVdBSectionsEquiv78 f T bij structural z = ((sections78 f).map z.asHom).hom := rfl

#print axioms originalSectionsEndRing78
#print axioms originalVdBSectionsEquiv78
#print axioms originalVdBSectionsEquiv_apply78
end HigherReconstruction.D5ActualAffine.OriginalCurveMark
end
