import HigherReconstruction.HHBarCutFunctorial

/-!
# §4: strict morphisms and their actual cohomology maps

No common H⁰ algebra is required of source and target. The argument
uses only the chain and grading equations of an algebra map. This
allows the same statement on Q and on its good quotients without
first picking bases on those quotients.
-/
namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}



variable {A' A'' R' R'' Q' Q'' : Type u} [Ring R'] [Algebra k R'] [Ring R''] [Algebra k R'']
  [Ring Q'] [Algebra k Q'] [Ring Q''] [Algebra k Q'']
  {M' : Model k A' R'} {P' : DGSide M' Q'} {M'' : Model k A'' R''} {P'' : DGSide M'' Q''}
  {c b : ℤ}


structure StrictDG (V : ℤ → Submodule k Q) (d : Q →ₗ[k] Q)
    (V' : ℤ → Submodule k Q') (d' : Q' →ₗ[k] Q') where
  alg : Q →ₐ[k] Q'
  grade : ∀ {i : ℤ} {x : Q}, x ∈ V i → alg x ∈ V' i
  chain : ∀ x, alg (d x) = d' (alg x)

namespace StrictDG
variable {V : ℤ → Submodule k Q} {d : Q →ₗ[k] Q} {V' : ℤ → Submodule k Q'}
  {d' : Q' →ₗ[k] Q'} {V'' : ℤ → Submodule k Q''} {d'' : Q'' →ₗ[k] Q''}
  (F : StrictDG V d V' d') (G : StrictDG V' d' V'' d'')


@[ext]
theorem ext {F H : StrictDG V d V' d'} (e : ∀ x, F.alg x = H.alg x) : F = H := by
  have eq : F.alg = H.alg := AlgHom.ext e
  cases F
  cases H
  simp_all

def ident (V : ℤ → Submodule k Q) (d : Q →ₗ[k] Q) : StrictDG V d V d where
  alg := AlgHom.id k Q
  grade h := h
  chain _ := rfl

def thenMap : StrictDG V d V'' d'' where
  alg := G.alg.comp F.alg
  grade h := G.grade (F.grade h)
  chain x := by rw [AlgHom.comp_apply,AlgHom.comp_apply,F.chain,G.chain]

noncomputable def cycles (i : ℤ) : At.cycles V d i →ₗ[k] At.cycles V' d' i :=
  F.alg.toLinearMap.restrict (by
    intro x hx
    have e : d x = 0 := hx.2
    refine ⟨F.grade hx.1,?_⟩
    change d' (F.alg x) = 0
    rw [← F.chain,e,map_zero])

noncomputable def onH (i : ℤ) : At.H V d i →ₗ[k] At.H V' d' i :=
  (At.boundaries V d i).mapQ _ (F.cycles i) (by
    rintro x ⟨y,hy,e⟩
    exact ⟨F.alg y,F.grade hy,(F.chain y).symm.trans (congrArg F.alg e)⟩)

theorem onH_mk (i : ℤ) (x : At.cycles V d i) :
    F.onH i ((At.boundaries V d i).mkQ x) = (At.boundaries V' d' i).mkQ (F.cycles i x) := rfl

theorem ident_H (i : ℤ) (x : At.H V d i) : (ident V d).onH i x = x := by
  obtain ⟨x,rfl⟩ := (At.boundaries V d i).mkQ_surjective x
  rfl

theorem thenMap_H (i : ℤ) (x : At.H V d i) : (F.thenMap G).onH i x = G.onH i (F.onH i x) := by
  obtain ⟨x,rfl⟩ := (At.boundaries V d i).mkQ_surjective x
  rfl

def QuasiIso : Prop := ∀ i, Function.Bijective (F.onH i)

theorem quasi_ident (V : ℤ → Submodule k Q) (d : Q →ₗ[k] Q) : (ident V d).QuasiIso := by
  intro i
  rw [show (ident V d).onH i = LinearMap.id from LinearMap.ext (ident_H i)]
  exact Function.bijective_id

theorem quasi_comp (hf : F.QuasiIso) (hg : G.QuasiIso) : (F.thenMap G).QuasiIso := by
  intro i
  rw [show (F.thenMap G).onH i = (G.onH i).comp (F.onH i) from LinearMap.ext (F.thenMap_H G i)]
  exact (hg i).comp (hf i)

end StrictDG

variable (P) (c)

noncomputable def cutArrow : StrictDG P.weight P.dQ (P.truncW c) (P.truncD c) where
  alg := P.projCut c
  grade h := P.trunc_mem c h
  chain x := (P.truncD_mk c x).symm

theorem cutArrow_H (i : ℤ) : (P.cutArrow c).onH i = P.cohomologyProjection c i := rfl

variable {c}

noncomputable def stepArrow (h : c ≤ b) : StrictDG (P.truncW c) (P.truncD c)
    (P.truncW b) (P.truncD b) where
  alg := P.cutMap h
  grade e := P.cutMap_weight h e
  chain := P.cutMap_d h

theorem stepArrow_H (h : c ≤ b) (i : ℤ) :
    (P.stepArrow h).onH i = P.cohomologyMap h i := rfl

#print axioms StrictDG.thenMap_H
#print axioms StrictDG.quasi_comp
#print axioms cutArrow_H
#print axioms stepArrow_H
end HigherReconstruction.HHBarMap.DGSide


