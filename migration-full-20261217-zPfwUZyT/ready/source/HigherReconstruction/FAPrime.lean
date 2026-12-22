import HigherReconstruction.FAResidue

/-!
# Finiteness and dual extension survive localization at each prime
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {R M N F G X : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G] [AddCommGroup X] [Module R X]


variable (S : Submonoid R)

theorem comap_reflect (I J : Ideal (Localization S))
    (le : Ideal.comap (algebraMap R (Localization S)) I ≤
      Ideal.comap (algebraMap R (Localization S)) J) : I ≤ J := by
  intro x hx
  obtain ⟨⟨r,t⟩,e⟩ := IsLocalizedModule.surj S (Algebra.linearMap R (Localization S)) x
  have H : algebraMap R (Localization S) (t:R) * x =
      algebraMap R (Localization S) r := by
    rw [←Algebra.smul_def]
    exact e
  have h : algebraMap R (Localization S) r ∈ J := le (show r ∈
      Ideal.comap (algebraMap R (Localization S)) I from by
        change algebraMap R (Localization S) r ∈ I
        rw [←H]; exact I.mul_mem_left _ hx)
  obtain ⟨u,hu⟩ := (IsLocalization.map_units (Localization S) t).exists_left_inv
  rw [←H] at h
  have z := J.mul_mem_left u h
  rwa [←mul_assoc,hu,one_mul] at z

def embedding : Ideal (Localization S) ↪o Ideal R where
  toFun := Ideal.comap (algebraMap R (Localization S))
  inj' := fun I J he => le_antisymm (comap_reflect S I J he.le) (comap_reflect S J I he.ge)
  map_rel_iff' := ⟨comap_reflect S _ _,fun h => Ideal.comap_mono h⟩

theorem noeth [IsNoetherianRing R] : IsNoetherianRing (Localization S) := by
  have h : IsNoetherianRing R := inferInstance
  rw [isNoetherianRing_iff,isNoetherian_iff] at h ⊢
  exact OrderEmbedding.wellFounded (embedding S).dual h

theorem free_loc [Module.Free R F] : Module.Free (Localization S) (LocalizedModule S F) :=
  Module.Free.of_basis ((Module.Free.chooseBasis R F).ofIsLocalizedModule (Localization S) S
    (LocalizedModule.mkLinearMap S F))

def specialize (e : Slice R N F M) :
    Slice (Localization S) (LocalizedModule S N) (LocalizedModule S F) (LocalizedModule S M) :=
  ⟨LocalizedModule.map S e.i,LocalizedModule.map S e.p,
    LocalizedModule.map_injective S _ e.inj,LocalizedModule.map_surjective S _ e.onto,
    exact_at S _ _ e.exactness⟩

variable (P : Ideal R) [P.IsPrime]

theorem dual_loc [Module.Finite R N] [IsDomain R] (e : Slice R N F M)
    (h : e.Extends R) : (specialize P.primeCompl e).Extends (loc P) := by
  intro v
  let f := (v.restrictScalars R).comp (LocalizedModule.mkLinearMap P.primeCompl N)
  obtain ⟨a,g,hg⟩ := clear P.primeCompl f (Algebra.linearMap R (loc P))
    (IsLocalization.injective (loc P) P.primeCompl_le_nonZeroDivisors)
  obtain ⟨b,hb⟩ := h g
  let L := IsLocalizedModule.mapExtendScalars P.primeCompl
    (LocalizedModule.mkLinearMap P.primeCompl F) (Algebra.linearMap R (loc P)) (loc P) b
  obtain ⟨u,hu⟩ := (IsLocalization.map_units (loc P) a).exists_left_inv
  refine ⟨u • L,fun y => ?_⟩
  obtain ⟨⟨x,t⟩,hy⟩ := IsLocalizedModule.surj P.primeCompl
    (LocalizedModule.mkLinearMap P.primeCompl N) y
  have H : algebraMap R (loc P) (t:R) • y = LocalizedModule.mk x 1 := by
    rw [IsScalarTower.algebraMap_smul]
    exact hy
  apply (IsLocalization.map_units (loc P) t).smul_bijective.1
  change algebraMap R (loc P) (t:R) • (u • L) (LocalizedModule.map P.primeCompl e.i y) =
    algebraMap R (loc P) (t:R) • v y
  rw [←map_smul (u • L),←map_smul (LocalizedModule.map P.primeCompl e.i),←map_smul v,
    H,LocalizedModule.map_mk,LinearMap.smul_apply]
  have eq : L (LocalizedModule.mk (e.i x) 1) = algebraMap R (loc P) (b (e.i x)) :=
    IsLocalizedModule.map_apply P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl F)
      (Algebra.linearMap R (loc P)) b (e.i x)
  have hx : algebraMap R (loc P) (g x) = algebraMap R (loc P) (a:R) • f x := by
    rw [IsScalarTower.algebraMap_smul]
    exact hg x
  rw [eq,hb,hx,←mul_smul,hu,one_smul]
  rfl

#print axioms noeth
#print axioms specialize
#print axioms dual_loc
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

