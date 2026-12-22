import HigherReconstruction.DiagonalBRTVTest

/-! Ordinary cokernels of the two-by-two upper triangular block
matrix. Inclusion and projection are the literal selected row
maps, to be specialized to the original MF mapping cone. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.BlockCoker31
universe u v
variable {R : Type u} [CommRing R] {A B M N : Type v}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (dY : A →ₗ[R] B) (dX : M →ₗ[R] N) (f : M →ₗ[R] B)

def block31 : (A×M) →ₗ[R] (B×N) :=
  ((dY.comp (LinearMap.fst _ _ _)) + (f.comp (LinearMap.snd _ _ _))).prod
    (dX.comp (LinearMap.snd _ _ _))

def incl31 : (B ⧸ LinearMap.range dY) →ₗ[R] ((B×N) ⧸ LinearMap.range (block31 dY dX f)) :=
  (LinearMap.range dY).mapQ (LinearMap.range (block31 dY dX f))
    ((LinearMap.id : B →ₗ[R] B).prod (0 : B →ₗ[R] N)) (by
      rintro b ⟨a,rfl⟩
      refine ⟨(a,0),?_⟩
      change (dY a+f 0,dX 0)=(dY a,0)
      rw [map_zero,add_zero,map_zero])

def proj31 : ((B×N) ⧸ LinearMap.range (block31 dY dX f)) →ₗ[R] (N ⧸ LinearMap.range dX) :=
  (LinearMap.range (block31 dY dX f)).mapQ (LinearMap.range dX) (LinearMap.snd _ _ _) (by
    rintro p ⟨a,rfl⟩
    exact ⟨a.2,rfl⟩)

theorem incl_mk31 (b : B) :
    incl31 dY dX f ((LinearMap.range dY).mkQ b) =
      (LinearMap.range (block31 dY dX f)).mkQ (b,0) := rfl

theorem proj_mk31 (z : B×N) :
    proj31 dY dX f ((LinearMap.range (block31 dY dX f)).mkQ z) =
      (LinearMap.range dX).mkQ z.2 := rfl

#print axioms block31
#print axioms incl31
#print axioms proj31
#print axioms incl_mk31
#print axioms proj_mk31
end HigherReconstruction.PointRecovery.Morita.Z2.BlockCoker31
end
