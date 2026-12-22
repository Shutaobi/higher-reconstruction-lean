import HigherReconstruction.DiagonalTowerComplex
import Mathlib.Algebra.Module.Projective

/-! Lift one actual raw cochain row through a Cover. The target pair
prescribes both its image and its differential, and its image
equations use the same Cover kernel. No bounded complex package
or finite lower bound is used. -/
noncomputable section
namespace HigherReconstruction.DiagonalTower

universe u v
variable {R : Type u} [CommRing R] {A B P : Cochain.{u,v} R}

abbrev nativeCoverPairedTarget31 (p : Chain A B) (n : ℤ) :
    Submodule R (B.X n × A.X (n + 1)) :=
  LinearMap.ker ((A.d (n + 1)).comp (LinearMap.snd R (B.X n) (A.X (n + 1)))) ⊓
    LinearMap.ker (((p.app (n + 1)).comp (LinearMap.snd R (B.X n) (A.X (n + 1)))) -
      (B.d n).comp (LinearMap.fst R (B.X n) (A.X (n + 1))))

def nativeCoverPairedMap31 (p : Chain A B) (n : ℤ) :
    A.X n →ₗ[R] nativeCoverPairedTarget31 p n :=
  ((p.app n).prod (A.d n)).codRestrict (nativeCoverPairedTarget31 p n) (by
    intro x
    refine ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
    · change A.d (n + 1) (A.d n x) = 0
      exact A.dd n x
    · change p.app (n + 1) (A.d n x) - B.d n (p.app n x) = 0
      rw [p.comm n x,sub_self])

theorem nativeCoverPairedMap_surjective31 (p : Chain A B) (hp : Cover p) (n : ℤ) :
    Function.Surjective (nativeCoverPairedMap31 p n) := by
  intro z
  have zd : A.d (n + 1) z.val.2 = 0 := LinearMap.mem_ker.mp z.property.1
  have zp : p.app (n + 1) z.val.2 - B.d n z.val.1 = 0 :=
    LinearMap.mem_ker.mp z.property.2
  obtain ⟨a,ha⟩ := hp.onto n z.val.1
  have hd : A.d (n + 1) (z.val.2 - A.d n a) = 0 := by
    rw [map_sub,zd,A.dd,sub_zero]
  have hker : p.app (n + 1) (z.val.2 - A.d n a) = 0 := by
    rw [map_sub,← p.comm n a,ha]
    exact zp
  obtain ⟨w,hw,hwker⟩ := hp.acyclic n (z.val.2 - A.d n a) hd hker
  refine ⟨a + w,Subtype.ext (Prod.ext ?_ ?_)⟩
  · change p.app n (a + w) = z.val.1
    rw [map_add,ha,hwker,add_zero]
  · change A.d n (a + w) = z.val.2
    rw [map_add,hw,add_comm (A.d n a),sub_add_cancel]

theorem projectiveChainLiftThroughCover_descendRow31
    (p : Chain A B) (hp : Cover p) (g : Chain P B) (n : ℤ)
    (hn : Module.Projective R (P.X n))
    (e₁ : P.X (n + 1) →ₗ[R] A.X (n + 1))
    (e₂ : P.X (n + 1 + 1) →ₗ[R] A.X (n + 1 + 1))
    (h₁ : ∀ x : P.X (n + 1), p.app (n + 1) (e₁ x) = g.app (n + 1) x)
    (hd₁ : ∀ x : P.X (n + 1), A.d (n + 1) (e₁ x) = e₂ (P.d (n + 1) x)) :
    ∃ e : P.X n →ₗ[R] A.X n,
      (∀ x, p.app n (e x) = g.app n x) ∧
      (∀ x, A.d n (e x) = e₁ (P.d n x)) := by
  letI : Module.Projective R (P.X n) := hn
  let z : P.X n →ₗ[R] nativeCoverPairedTarget31 p n :=
    ((g.app n).prod (e₁.comp (P.d n))).codRestrict (nativeCoverPairedTarget31 p n) (by
      intro x
      refine ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
      · change A.d (n + 1) (e₁ (P.d n x)) = 0
        rw [hd₁,P.dd,map_zero]
      · change p.app (n + 1) (e₁ (P.d n x)) - B.d n (g.app n x) = 0
        rw [h₁,g.comm n x,sub_self])
  obtain ⟨e,he⟩ := Module.projective_lifting_property
    (nativeCoverPairedMap31 p n) z (nativeCoverPairedMap_surjective31 p hp n)
  have hAt (x : P.X n) : nativeCoverPairedMap31 p n (e x) = z x :=
    DFunLike.congr_fun he x
  exact ⟨e,fun x => congrArg (fun y : nativeCoverPairedTarget31 p n => y.val.1) (hAt x),
    fun x => congrArg (fun y : nativeCoverPairedTarget31 p n => y.val.2) (hAt x)⟩

#print axioms nativeCoverPairedMap_surjective31
#print axioms projectiveChainLiftThroughCover_descendRow31
end HigherReconstruction.DiagonalTower
end
