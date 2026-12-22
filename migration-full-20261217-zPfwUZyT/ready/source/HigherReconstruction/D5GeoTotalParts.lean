import HigherReconstruction.D5GeoTotalCycles

/-! Homogeneous cohomology is recovered on the nose from the
total quotient, in both directions, in every integer degree. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace PeriodFold
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide
  HigherReconstruction.Periodic HigherReconstruction.BarCoderivation
universe u
variable {K : Type u} [Field K] {A L L' : AlgebraDG K}

def inCycles (L : AlgebraDG K) (i : ℤ) : Cy L i →ₗ[K] cycles L where
  toFun x := ⟨x.val,x.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def embed (L : AlgebraDG K) (i : ℤ) : H L i →ₗ[K] Total L :=
  (At.boundaries L.W L.d i).liftQ ((classOf L).toLinearMap.comp (inCycles L i)) (by
    rintro a ⟨b,_,hb⟩
    exact vanishes.mpr ⟨b,hb⟩)

theorem embed_cls (i : ℤ) (a : Cy L i) :
    embed L i (cls L i a) = classOf L (inCycles L i a) := rfl

theorem cls_surj (L : AlgebraDG K) (i : ℤ) : Function.Surjective (cls L i) :=
  Submodule.mkQ_surjective _

theorem embed_product {i j l : ℤ} (a : Cy L i) (b : Cy L j) (e : i+j=l) :
    embed L l (cls L l (product a b e)) =
    embed L i (cls L i a) * embed L j (cls L j b) := by
  rw [embed_cls,embed_cls,embed_cls,← map_mul]
  rfl

theorem embed_unit (L : AlgebraDG K) :
    embed L 0 (cls L 0 (unitCy L)) = 1 := map_one (classOf L)

local instance grading (L : AlgebraDG K) : DirectSum.Decomposition L.W :=
  L.valid.grading.chooseDecomposition

def cut (L : AlgebraDG K) (i : ℤ) : cycles L →ₗ[K] Cy L i :=
  ((At.part L.W i).comp (cycles L).val.toLinearMap).codRestrict _ (fun x =>
    ⟨At.part_mem _ _ _,At.part_closed L.W L.d (fun _ _ h => L.valid.shift h) i x.val x.property⟩)

def proj (L : AlgebraDG K) (i : ℤ) : Total L →ₗ[K] H L i :=
  ((boundaries L).restrictScalars K).liftQ ((cls L i).comp (cut L i)) (by
    rintro x ⟨a,ha⟩
    apply (At.zero_iff (cut L i x)).mpr
    refine ⟨At.part L.W (i-1) a,At.part_mem _ _ _,?_⟩
    change L.d _ = At.part L.W i x.val
    rw [At.part_d L.W L.d (fun _ _ h => L.valid.shift h),ha])

theorem proj_class (i : ℤ) (x : cycles L) :
    proj L i (classOf L x) = cls L i (cut L i x) := rfl

theorem proj_embed (i : ℤ) (x : H L i) : proj L i (embed L i x) = x := by
  obtain ⟨a,rfl⟩ := cls_surj L i x
  rw [embed_cls,proj_class]
  exact congrArg (cls L i) (Subtype.ext (At.part_hit L.W a.property.1))

theorem proj_miss {i j : ℤ} (ne : j ≠ i) (x : H L j) :
    proj L i (embed L j x) = 0 := by
  obtain ⟨a,rfl⟩ := cls_surj L j x
  rw [embed_cls,proj_class,show cut L i (inCycles L j a) = 0 from
    Subtype.ext (At.part_miss L.W a.property.1 ne),map_zero]

theorem embed_injective (L : AlgebraDG K) (i : ℤ) : Function.Injective (embed L i) :=
  Function.LeftInverse.injective (proj_embed i)

def piece (L : AlgebraDG K) (i : ℤ) : Total L →ₗ[K] Total L :=
  (embed L i).comp (proj L i)

theorem hit (i : ℤ) (x : H L i) : piece L i (embed L i x) = embed L i x := by
  rw [piece,LinearMap.comp_apply,proj_embed]

theorem miss {i j : ℤ} (ne : j ≠ i) (x : H L j) :
    piece L i (embed L j x) = 0 := by rw [piece,LinearMap.comp_apply,proj_miss ne,map_zero]

end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
