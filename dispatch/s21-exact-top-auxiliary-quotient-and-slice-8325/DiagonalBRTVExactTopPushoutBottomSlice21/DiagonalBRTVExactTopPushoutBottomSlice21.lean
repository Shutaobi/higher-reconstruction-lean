import HigherReconstruction.DiagonalBRTVExactTopPushoutQuotient21

/-! The ordinary pushout quotient of the very same g,j′ has
the same quotient endpoint S′. This is the converse
exact-row input, not an invocation of distinguished triangles. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice

universe u
variable {R A B J S : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup J] [Module R J] [AddCommGroup S] [Module R S]

theorem topPushoutIncl_injective21 (top : Slice R A J S) (g : A →ₗ[R] B) :
    Function.Injective (topPushoutIncl21 top g) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  let K := LinearMap.range (topPushoutRelation21 top g)
  have hy₀ : K.mkQ (y,0) = 0 := hy
  obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero K).mp hy₀
  have hxj : top.i x = 0 := congrArg Prod.snd hx
  have hx₀ : x = 0 := top.inj (hxj.trans (map_zero top.i).symm)
  have hy₁ : -g x = y := congrArg Prod.fst hx
  rw [hx₀,map_zero,neg_zero] at hy₁
  exact hy₁.symm

theorem topPushoutProj_onto21 (top : Slice R A J S) (g : A →ₗ[R] B) :
    Function.Surjective (topPushoutProj21 top g) := by
  intro s
  obtain ⟨z,hz⟩ := top.onto s
  exact ⟨topPushoutFreeLeg21 top g z,(topPushout_projOnFreeLeg21 top g z).trans hz⟩

theorem topPushoutProj_exact21 (top : Slice R A J S) (g : A →ₗ[R] B)
    (w : TopPushoutQuotient21 top g) :
    topPushoutProj21 top g w = 0 ↔ ∃ y, topPushoutIncl21 top g y = w := by
  let K := LinearMap.range (topPushoutRelation21 top g)
  constructor
  · intro hw
    obtain ⟨⟨y,z⟩,rfl⟩ := K.mkQ_surjective w
    change top.p z = 0 at hw
    obtain ⟨x,hx⟩ := (top.exactness z).mp hw
    refine ⟨y+g x,?_⟩
    have hp : ((y,0) : B × J)+(0,z) = (y,z) := Prod.ext (add_zero _) (zero_add _)
    calc
      _ = topPushoutIncl21 top g y + topPushoutIncl21 top g (g x) := map_add _ _ _
      _ = topPushoutIncl21 top g y + topPushoutFreeLeg21 top g z := by
        rw [topPushout_left21 top g x,hx]
      _ = _ := by
        change K.mkQ (y,0) + K.mkQ (0,z) = K.mkQ (y,z)
        rw [← map_add,hp]
  · rintro ⟨y,rfl⟩
    exact topPushout_projOnIncl21 top g y

def topPushoutBottomSlice21 (top : Slice R A J S) (g : A →ₗ[R] B) :
    Slice R B (TopPushoutQuotient21 top g) S where
  i := topPushoutIncl21 top g
  p := topPushoutProj21 top g
  inj := topPushoutIncl_injective21 top g
  onto := topPushoutProj_onto21 top g
  exactness := topPushoutProj_exact21 top g

#print axioms topPushoutIncl_injective21
#print axioms topPushoutProj_onto21
#print axioms topPushoutProj_exact21
#print axioms topPushoutBottomSlice21
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice
end
