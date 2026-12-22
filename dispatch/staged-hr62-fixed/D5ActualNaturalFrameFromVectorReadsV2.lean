import D5ActualChartFreeRetractLocalization

/-! Coordinate naturality follows from matching the *actual* basis
vectors of one sheaf along a genuine open restriction. The coordinates
are not independently chosen after base change. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v} [Fintype I] [DecidableEq I]
variable {V W : X.Opens}

theorem nativeActualFrame_natural_of_vectorReads
    (h : W ≤ V)
    (F : chartSections V T ≃ₗ[chartRing V] (I → chartRing V))
    (G : chartSections W T ≃ₗ[chartRing W] (I → chartRing W))
    (reads : ∀ i, nativeActualSectionsRestriction V W h T (F.symm (Pi.single i 1)) =
      G.symm (Pi.single i 1)) :
    (∀ z : I → chartRing V,
      nativeActualSectionsRestriction V W h T (F.symm z) =
        G.symm (fun k => (X.presheaf.map (homOfLE h).op).hom (z k))) ∧
    (∀ (x : chartSections V T) (k : I),
      G (nativeActualSectionsRestriction V W h T x) k =
        (X.presheaf.map (homOfLE h).op).hom (F x k)) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op V)
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  let q : R →+* D := (X.presheaf.map (homOfLE h).op).hom
  letI : Algebra (R) (D) := q.toAlgebra
  letI : Module (R) (chartSections W T) := nativeActualSectionModule V W h T
  letI : IsScalarTower (R) (D) (chartSections W T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower (R) (D) (I → D) := by
    apply IsScalarTower.of_algebraMap_smul
    intro a x
    funext k
    exact (Algebra.smul_def a (x k)).symm
  let c : (I → R) →ₗ[R] (I → D) :=
    LinearMap.compLeft (Algebra.linearMap (R) (D)) I
  let r : chartSections V T →ₗ[R] chartSections W T := nativeActualSectionsRestriction V W h T
  let p : (I → D) →ₗ[R] chartSections W T :=
    G.symm.toLinearMap.restrictScalars (R)
  have coord (i : I) : c (Pi.single i (1 : R)) = Pi.single i (1 : D) := by
    funext k
    change q (Pi.single i (1 : R) k) = Pi.single i (1 : D) k
    by_cases hk : k = i
    · subst k
      simp
    · simp [Pi.single_apply, hk, Ne.symm hk]
  have key : r.comp F.symm.toLinearMap = p.comp c := by
    apply (Pi.basisFun (R) I).ext
    intro i
    rw [Pi.basisFun_apply]
    change r (F.symm (Pi.single i 1)) = G.symm (c (Pi.single i 1))
    rw [coord]
    exact reads i
  have projection (z : I → R) : r (F.symm z) = G.symm (fun k => q (z k)) :=
    LinearMap.congr_fun key z
  refine ⟨projection, ?_⟩
  intro x k
  have t := projection (F x)
  rw [F.symm_apply_apply] at t
  exact (congrArg (fun z : chartSections W T => G z k) t).trans
    (congrArg (fun z : I → D => z k) (G.apply_symm_apply _))

variable {U : X.Opens}

def nativeActualChartFreeRetract_of_naturalFrameVectors
    (F : ∀ (V : X.Opens), V ≤ U → chartSections V T ≃ₗ[chartRing V] (I → chartRing V))
    (read : ∀ {V W : X.Opens} (hVU : V ≤ U) (hWV : W ≤ V) (i : I),
      nativeActualSectionsRestriction V W hWV T ((F V hVU).symm (Pi.single i 1)) =
        (F W (hWV.trans hVU)).symm (Pi.single i 1)) :
    NativeActualChartFreeRetract T U I where
  inclusion V h := (F V h).toLinearMap
  projection V h := (F V h).symm.toLinearMap
  split V h x := (F V h).symm_apply_apply x
  readInclusion hVU hWV x k :=
    (nativeActualFrame_natural_of_vectorReads hWV (F _ hVU) (F _ (hWV.trans hVU))
      (read hVU hWV)).2 x k
  readProjection hVU hWV x :=
    (nativeActualFrame_natural_of_vectorReads hWV (F _ hVU) (F _ (hWV.trans hVU))
      (read hVU hWV)).1 x

#print axioms nativeActualFrame_natural_of_vectorReads
#print axioms nativeActualChartFreeRetract_of_naturalFrameVectors
end HigherReconstruction.D5ActualAffine
end
