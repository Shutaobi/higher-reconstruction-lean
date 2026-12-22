import D5ActualStructureModuleFiniteProjective

/-! A pointwise chart consumer for the right arrow in the actual
one-curve extension. If the original source P is trivialized, a
surjective section evaluation of P → L supplies the inverse chart
scalar map for the literal composite O → P → L. No determinant,
curve identification, or marked End map enters this argument. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} {P L : X.Modules}

theorem nativeActualRankOneQuotientChartProjection (W : X.Opens)
    (e : nativeStructureModule X ≅ P) (q : P ⟶ L)
    (c : chartSections W L ≃ₗ[chartRing W] chartRing W)
    (surj : Function.Surjective (q.val.app (op W)).hom) :
    ∃ b : chartSections W L →ₗ[chartRing W] chartRing W,
      b ((e.hom ≫ q).val.app (op W) (1 : chartRing W)) = 1 ∧
      ∀ y : chartSections W L, (e.hom ≫ q).val.app (op W) (b y) = evalLinear W L (𝟙 L) y := by
  let E := (SheafOfModules.evaluation X.ringCatSheaf (op W)).mapIso e
  let Q : chartSections W P →ₗ[chartRing W] chartSections W L := (q.val.app (op W)).hom
  let J : chartRing W →ₗ[chartRing W] chartSections W L := ((e.hom ≫ q).val.app (op W)).hom
  have read (x : chartRing W) : J x = Q (E.hom x) := rfl
  obtain ⟨z, hz⟩ := surj (c.symm 1)
  let w : chartRing W := E.inv z
  have hE : E.hom w = z :=
    congrArg (fun k : chartSections W P ⟶ chartSections W P => k z) E.inv_hom_id
  have hw : J w = c.symm 1 := (read w).trans ((congrArg Q hE).trans hz)
  let b : chartSections W L →ₗ[chartRing W] chartRing W := w • c.toLinearMap
  refine ⟨b, ?_, ?_⟩
  · change w * c (J 1) = 1
    calc
      _ = c (w • J 1) := (c.map_smul w (J 1)).symm
      _ = c (J w) := by rw [← J.map_smul, smul_eq_mul, mul_one]
      _ = _ := (congrArg c hw).trans (c.apply_symm_apply 1)
  · intro y
    change J (w * c y) = y
    calc
      _ = J (c y • w) := congrArg J (mul_comm w (c y))
      _ = c y • J w := J.map_smul _ _
      _ = c y • c.symm 1 := congrArg (fun x : chartSections W L => c y • x) hw
      _ = c.symm (c y • 1) := (c.symm.map_smul (c y) 1).symm
      _ = _ := by rw [smul_eq_mul, mul_one, c.symm_apply_apply]

#print axioms nativeActualRankOneQuotientChartProjection
end HigherReconstruction.D5ActualAffine
end
