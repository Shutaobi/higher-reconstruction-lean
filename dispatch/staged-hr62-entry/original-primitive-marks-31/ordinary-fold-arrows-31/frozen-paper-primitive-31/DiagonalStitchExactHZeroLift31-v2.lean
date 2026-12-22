import HigherReconstruction.DiagonalEnhancementCone

/-! A specified H⁰ commutative square in a fixed table lifts to a real
closed morphism of the specified upper-triangular cones. The off-diagonal
entry is a degree −1 primitive of the defect for these very representatives. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Stitch
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cls cls_eq)
universe u v w b
variable {k : Type u} [Field k] {S : Type w} {J : Type b}
variable {L : Table.{u,v,w} k S} {X Y : J → S} {a b₀ : J}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

theorem exactHZeroLift31 (m : ∀ j, L.Match (X j) (Y j))
    (x : L.ZMap (X a) (X b₀) 0) (y : L.ZMap (Y a) (Y b₀) 0)
    (h : L.comp (zero_add (0 : ℤ)) (degreeZero (m b₀).f) (degreeZero x) =
      L.comp (zero_add (0 : ℤ)) (degreeZero y) (degreeZero (m a).f)) :
    ∃ z : (bridge m).ZMap a b₀ 0,
      ((left m).f a b₀).app 0 z.val = x.val ∧
      ((right m).f a b₀).app 0 z.val = y.val := by
  let e := zero_add (0 : ℤ)
  have hc : cls (L.hom (X a) (Y b₀)) 0 (L.zcomp e (m b₀).f x) =
      cls (L.hom (X a) (Y b₀)) 0 (L.zcomp e y (m a).f) :=
    ((L.comp_cls e (m b₀).f x).symm.trans h).trans (L.comp_cls e y (m a).f)
  have hb :
      L.m e (m b₀).f.val x.val - L.m e y.val (m a).f.val ∈ boundaries (L.hom (X a) (Y b₀)) 0 :=
    (cls_eq _ _).mp hc
  obtain ⟨u₀,hu₀⟩ :=
    (boundary_at (D := L.hom (X a) (Y b₀)) (n := (-1 : ℤ)) _).mp hb
  let z : Box L X Y a b₀ 0 := (x.val,y.val,u₀)
  refine ⟨⟨z,?_⟩,rfl,rfl⟩
  have hu₀' : atD (L.hom (X a) (Y b₀)) (-1 : ℤ) 0 (by decide) u₀ =
      L.m e (m b₀).f.val x.val - L.m e y.val (m a).f.val := hu₀
  have hz : core m z = 0 := by
    change L.m e (m b₀).f.val x.val - L.m e y.val (m a).f.val -
      atD (L.hom (X a) (Y b₀)) (-1 : ℤ) 0 (by decide) u₀ = 0
    rw [hu₀',sub_self]
  change (hom m a b₀).d 0 z = 0
  rw [differential]
  refine Prod.ext x.property (Prod.ext y.property ?_)
  change move _ _ (core m z) = 0
  rw [hz,map_zero]

#print axioms exactHZeroLift31
end HigherReconstruction.PointRecovery.Morita.Table.Stitch
end
