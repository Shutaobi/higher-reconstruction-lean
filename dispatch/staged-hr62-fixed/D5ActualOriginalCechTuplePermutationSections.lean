import D5ActualOriginalEndCechStacksTupleDifferential

/-! Reindexing one tuple by a permutation keeps its actual intersection.
Its section transport is the real presheaf map along the equality of
opens, including the actual scalar-ring read. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable {X : Scheme.{u}} {V W : X.Opens}

def nativeActualRingOfOpenEq (h : V = W) : chartRing V ≃+* chartRing W := by
  subst W
  exact RingEquiv.refl _

def nativeActualSectionsOfOpenEq (M : X.Modules) (h : V = W) :
    chartSections V M ≃+ chartSections W M := by
  subst W
  exact AddEquiv.refl _

theorem nativeActualRingOfOpenEq_read (h : V = W) (a : chartRing V) :
    nativeActualRingOfOpenEq h a = (X.presheaf.map (eqToHom h.symm).op).hom a := by
  subst W
  exact (congrArg
    (fun f : X.presheaf.obj (op V) ⟶ X.presheaf.obj (op V) => f.hom a)
    (X.presheaf.map_id (op V))).symm

theorem nativeActualSectionsOfOpenEq_read (M : X.Modules) (h : V = W) (x : chartSections V M) :
    nativeActualSectionsOfOpenEq M h x = M.val.map (eqToHom h.symm).op x := by
  subst W
  exact (congrArg
    (fun f : M.val.presheaf.obj (op V) ⟶ M.val.presheaf.obj (op V) => f x)
    (M.val.presheaf.map_id (op V))).symm

theorem nativeActualSectionsOfOpenEq_smul (M : X.Modules) (h : V = W)
    (a : chartRing V) (x : chartSections V M) :
    nativeActualSectionsOfOpenEq M h (a • x) =
      nativeActualRingOfOpenEq h a • nativeActualSectionsOfOpenEq M h x := by
  subst W
  rfl

variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalCechTupleOpen_perm {n : ℕ}
    (t : Fin (n + 1) → Fin 6) (σ : Equiv.Perm (Fin (n + 1))) :
    nativeD5OriginalCechTupleOpen K (t ∘ σ) = nativeD5OriginalCechTupleOpen K t := by
  have hs : Finset.univ.image (t ∘ σ) = Finset.univ.image t := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨σ j,hj⟩
    · rintro ⟨j,hj⟩
      exact ⟨σ.symm j, (congrArg t (σ.apply_symm_apply j)).trans hj⟩
  calc
    _ = nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K)
        (Finset.univ.image (t ∘ σ)) := nativeD5OriginalCechTupleOpen_support K (t ∘ σ)
    _ = nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K)
        (Finset.univ.image t) :=
      congrArg (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K)) hs
    _ = _ := (nativeD5OriginalCechTupleOpen_support K t).symm

def nativeD5OriginalEndCechTuplePermSections (T : (literalSixChartScheme K).Modules) {n : ℕ}
    (t : Fin (n + 1) → Fin 6) (σ : Equiv.Perm (Fin (n + 1))) :
    chartSections (nativeD5OriginalCechTupleOpen K (t ∘ σ)) (nativeActualMeetEndModuleSheaf T)
      ≃+ chartSections (nativeD5OriginalCechTupleOpen K t) (nativeActualMeetEndModuleSheaf T) :=
  nativeActualSectionsOfOpenEq (nativeActualMeetEndModuleSheaf T)
    (nativeD5OriginalCechTupleOpen_perm K t σ)

theorem nativeD5OriginalEndCechTuplePermSections_read (T : (literalSixChartScheme K).Modules)
    {n : ℕ} (t : Fin (n + 1) → Fin 6) (σ : Equiv.Perm (Fin (n + 1)))
    (x : chartSections (nativeD5OriginalCechTupleOpen K (t ∘ σ)) (nativeActualMeetEndModuleSheaf T)) :
    nativeD5OriginalEndCechTuplePermSections K T t σ x =
      (nativeActualMeetEndModuleSheaf T).val.map
        (eqToHom (nativeD5OriginalCechTupleOpen_perm K t σ).symm).op x :=
  nativeActualSectionsOfOpenEq_read (nativeActualMeetEndModuleSheaf T)
    (nativeD5OriginalCechTupleOpen_perm K t σ) x

#print axioms nativeActualRingOfOpenEq_read
#print axioms nativeActualSectionsOfOpenEq_read
#print axioms nativeActualSectionsOfOpenEq_smul
#print axioms nativeD5OriginalCechTupleOpen_perm
#print axioms nativeD5OriginalEndCechTuplePermSections_read
end HigherReconstruction.D5ActualAffine
end
