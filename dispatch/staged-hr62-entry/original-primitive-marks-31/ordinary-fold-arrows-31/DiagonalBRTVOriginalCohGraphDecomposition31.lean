import HigherReconstruction.DiagonalBRTVOriginalProjectionCategory31

/-! Elementary ordinary-arrow decomposition in the actual coherent
module category: f is an inclusion, an honest module automorphism,
and a projection. Its naturality square then follows from the squares
for those three actual arrows with the same biproduct component. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory
universe u v w
variable {R : Type u} [CommRing R]

def originalCohBinarySum31 (M N : OriginalCohCat31 R) : OriginalCohCat31 R :=
  ⟨{ M := M.coh.M × N.coh.M }⟩

abbrev originalCohBinaryIn31 (M N : OriginalCohCat31 R) : M ⟶ originalCohBinarySum31 M N :=
  LinearMap.inl R M.coh.M N.coh.M

abbrev originalCohBinaryOut31 (M N : OriginalCohCat31 R) : originalCohBinarySum31 M N ⟶ N :=
  LinearMap.snd R M.coh.M N.coh.M

def originalCohGraphShear31 {M N : OriginalCohCat31 R} (f : M ⟶ N) :
    M.coh.M × N.coh.M ≃ₗ[R] M.coh.M × N.coh.M where
  toFun z := (z.1,f z.1+z.2)
  invFun z := (z.1,z.2-f z.1)
  left_inv z := by
    apply Prod.ext rfl
    change (f z.1+z.2)-f z.1 = z.2
    rw [add_comm (f z.1) z.2, add_sub_cancel_right]
  right_inv z := by
    apply Prod.ext rfl
    change f z.1+(z.2-f z.1) = z.2
    rw [sub_eq_add_neg,add_left_comm,add_neg_cancel,add_zero]
  map_add' x y := by
    apply Prod.ext rfl
    change f (x.1+y.1)+(x.2+y.2) = (f x.1+x.2)+(f y.1+y.2)
    rw [map_add, add_add_add_comm]
  map_smul' r z := by
    apply Prod.ext rfl
    change f (r • z.1) + r • z.2 = r • (f z.1+z.2)
    rw [map_smul,smul_add]

def originalCohGraphAuto31 {M N : OriginalCohCat31 R} (f : M ⟶ N) :
    originalCohBinarySum31 M N ≅ originalCohBinarySum31 M N where
  hom := (originalCohGraphShear31 f).toLinearMap
  inv := (originalCohGraphShear31 f).symm.toLinearMap
  hom_inv_id := LinearMap.ext (originalCohGraphShear31 f).symm_apply_apply
  inv_hom_id := LinearMap.ext (originalCohGraphShear31 f).apply_symm_apply

theorem originalCohArrow_graph_decomp31 {M N : OriginalCohCat31 R} (f : M ⟶ N) :
    originalCohBinaryIn31 M N ≫ (originalCohGraphAuto31 f).hom ≫ originalCohBinaryOut31 M N = f := by
  apply LinearMap.ext
  intro z
  change f z + 0 = f z
  exact add_zero _

/-- Exact ordered naturality across the graph decomposition. It
does not assert naturality for the shear or for a changed eta. -/
theorem originalCohArrow_square_from_graph31 {C : Type w} [Category.{v} C]
    (A B : OriginalCohCat31 R ⥤ C) {M N : OriginalCohCat31 R} (f : M ⟶ N)
    (ηM : A.obj M ⟶ B.obj M) (ηN : A.obj N ⟶ B.obj N)
    (ηP : A.obj (originalCohBinarySum31 M N) ⟶ B.obj (originalCohBinarySum31 M N))
    (hIn : A.map (originalCohBinaryIn31 M N) ≫ ηP = ηM ≫ B.map (originalCohBinaryIn31 M N))
    (hAuto : A.map (originalCohGraphAuto31 f).hom ≫ ηP = ηP ≫ B.map (originalCohGraphAuto31 f).hom)
    (hOut : A.map (originalCohBinaryOut31 M N) ≫ ηN = ηP ≫ B.map (originalCohBinaryOut31 M N)) :
    A.map f ≫ ηN = ηM ≫ B.map f := by
  let i := originalCohBinaryIn31 M N
  let z := (originalCohGraphAuto31 f).hom
  let p := originalCohBinaryOut31 M N
  have h : i ≫ z ≫ p = f := originalCohArrow_graph_decomp31 f
  calc
    A.map f ≫ ηN = A.map i ≫ A.map z ≫ (A.map p ≫ ηN) := by
      rw [← h,A.map_comp,A.map_comp]
      simp only [Category.assoc]
    _ = A.map i ≫ (A.map z ≫ ηP) ≫ B.map p := by rw [hOut,Category.assoc]
    _ = (A.map i ≫ ηP) ≫ B.map z ≫ B.map p := by
      rw [hAuto]
      simp only [Category.assoc]
    _ = ηM ≫ B.map f := by
      rw [hIn,← h,B.map_comp,B.map_comp]
      simp only [Category.assoc]

#print axioms originalCohGraphAuto31
#print axioms originalCohArrow_graph_decomp31
#print axioms originalCohArrow_square_from_graph31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
