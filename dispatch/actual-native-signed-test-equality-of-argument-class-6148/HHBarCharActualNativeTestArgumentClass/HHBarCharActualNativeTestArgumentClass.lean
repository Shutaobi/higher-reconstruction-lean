import HigherReconstruction.DiagonalActionEvaluation

/-! Testing a closed cochain at a fixed object depends on the degree-zero
cohomology class of the test argument. In degree m the boundary
witness is the actual evaluation in degree -1, with its Koszul sign. -/
noncomputable section
namespace HigherReconstruction.DiagonalAction

open DiagonalRight DiagonalTower DiagonalEnriched DiagonalClasses DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
  {M N : ModuleR Q} {X : Q.Obj}

theorem test_eq_of_argument_cls (n : ℤ) (u y : cycles (M.c X) 0)
    (hu : cls (M.c X) 0 u = cls (M.c X) 0 y)
    (z : H (maps M N) n) :
    onH (test N (M := M) (X := X) u) n z =
      onH (test N (M := M) (X := X) y) n z := by
  obtain ⟨z,rfl⟩ := (exacts (maps M N) n).mkQ_surjective z
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
  rw [onH_cls,onH_cls]
  apply (cls_eq _ _).mpr
  let readZero : (M.c X).X 0 →ₗ[Λ] (N.c X).X (m+1) :=
    z.val.val X 0 (m+1) ⟨add_zero (m+1)⟩
  let readNeg : (M.c X).X (-1) →ₗ[Λ] (N.c X).X m :=
    z.val.val X (-1) m ⟨by omega⟩
  have hbound : u.val-y.val ∈ boundaries (M.c X) ((-1 : ℤ)+1) :=
    (cls_eq u y).mp hu
  obtain ⟨c,hc⟩ := (boundary_at (D := M.c X) (n := (-1 : ℤ)) _).mp hbound
  have hz : (maps M N).d (m+1) z.val = 0 := z.property
  have hd := maps_d z.val X (show (m+1)+(-1)=m by omega) c
  rw [hz] at hd
  have he : (N.c X).d m (readNeg c) -
      twist (m+1) (readZero ((M.c X).d (-1) c)) = 0 := hd.symm
  have hs := sub_eq_zero.mp he
  change readZero u.val - readZero y.val ∈ boundaries (N.c X) (m+1)
  rw [boundary_at]
  refine ⟨twist (m+1) (readNeg c),?_⟩
  calc
    (N.c X).d m (twist (m+1) (readNeg c)) =
        twist (m+1) ((N.c X).d m (readNeg c)) :=
      twist_map ((N.c X).d m) (m+1) (readNeg c)
    _ = readZero (u.val-y.val) := by
      rw [hs,hc]
      by_cases hp : (m+1)%2 = 0 <;> simp [twist,hp]
    _ = readZero u.val - readZero y.val := readZero.map_sub _ _

#print axioms test_eq_of_argument_cls
end HigherReconstruction.DiagonalAction
