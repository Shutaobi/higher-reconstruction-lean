import HigherReconstruction.HHBarStrictQuasi

/-!
# §4: the zeroth-stage algebra map is the actual H⁰ homomorphism

A cohomological isomorphism at zero gives an algebra isomorphism via
the actual degree-zero multiplication. The formula on a class is
checked before any identification with chosen coefficient algebras.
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


variable (P)

theorem zero_trunc_cycle (x : P.Trunc 0) : x ∈ At.cycles (P.truncW 0) (P.truncD 0) 0 := by
  constructor
  · obtain ⟨a,rfl⟩ := P.truncZero.surjective x
    obtain ⟨z,rfl⟩ := P.classZero_surjective a
    exact P.trunc_mem 0 (x:=z.val) z.property
  · change P.truncD 0 x = 0
    rw [P.truncD_zero,LinearMap.zero_apply]

noncomputable def zero_trunc_class :
    P.Trunc 0 →ₗ[k] At.H (P.truncW 0) (P.truncD 0) 0 :=
  (At.boundaries (P.truncW 0) (P.truncD 0) 0).mkQ.comp
    (LinearMap.id.codRestrict _ (P.zero_trunc_cycle))

theorem zero_trunc_class_bijective : Function.Bijective P.zero_trunc_class := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,_,e⟩ := (At.zero_iff ⟨x,P.zero_trunc_cycle x⟩).mp hx
    change P.truncD 0 y = x at e
    rw [P.truncD_zero,LinearMap.zero_apply] at e
    exact e.symm
  · intro y
    obtain ⟨x,rfl⟩ := (At.boundaries (P.truncW 0) (P.truncD 0) 0).mkQ_surjective y
    exact ⟨x.val,rfl⟩

variable {P}
namespace StrictDG
variable (F : StrictDG P.weight P.dQ P'.weight P'.dQ)
  (G : StrictDG P'.weight P'.dQ P''.weight P''.dQ)

theorem project_zero_class (x : P.Trunc 0) :
    (F.project 0).onH 0 (P.zero_trunc_class x) = P'.zero_trunc_class ((F.project 0).alg x) := rfl

theorem project_zero_bijective_iff :
    Function.Bijective (F.project 0).alg ↔ Function.Bijective (F.onH 0) := by
  rw [← F.project_H_iff 0 0 (le_refl _)]
  refine (Function.Bijective.of_comp_iff' P'.zero_trunc_class_bijective _).symm.trans ?_
  rw [show P'.zero_trunc_class ∘ (F.project 0).alg =
    (F.project 0).onH 0 ∘ P.zero_trunc_class from funext (fun x => (F.project_zero_class x).symm)]
  exact Function.Bijective.of_comp_iff _ P.zero_trunc_class_bijective

noncomputable def zeroHom : P.HZero →ₐ[k] P'.HZero :=
  P'.truncZero.symm.toAlgHom.comp ((F.project 0).alg.comp P.truncZero.toAlgHom)

theorem zeroHom_mk (x : P.degreeZero) :
    F.zeroHom (P.classZero x) = P'.classZero ⟨F.alg x.val,F.grade (i:=0) (x:=x.val) x.property⟩ := by
  apply P'.truncZero.injective
  change P'.truncZero (P'.truncZero.symm ((F.project 0).alg (P.truncZero (P.classZero x)))) = _
  rw [AlgEquiv.apply_symm_apply,truncZero_class,project_mk,truncZero_class]

theorem zeroHom_comp : (F.thenMap G).zeroHom = G.zeroHom.comp F.zeroHom := by
  apply AlgHom.ext
  intro x
  obtain ⟨y,rfl⟩ := P.classZero_surjective x
  rw [zeroHom_mk,AlgHom.comp_apply,zeroHom_mk,zeroHom_mk]
  rfl

theorem zeroHom_ident (P : DGSide M Q) :
    (ident P.weight P.dQ).zeroHom = AlgHom.id k P.HZero := by
  apply AlgHom.ext
  intro x
  obtain ⟨y,rfl⟩ := P.classZero_surjective x
  rw [zeroHom_mk]
  rfl

theorem zeroHom_bijective_iff : Function.Bijective F.zeroHom ↔ Function.Bijective (F.onH 0) := by
  change Function.Bijective (P'.truncZero.symm ∘ ((F.project 0).alg ∘ P.truncZero)) ↔ _
  rw [Function.Bijective.of_comp_iff' P'.truncZero.symm.bijective,
    Function.Bijective.of_comp_iff _ P.truncZero.bijective,F.project_zero_bijective_iff]

noncomputable def zeroEquiv (h : Function.Bijective (F.onH 0)) : P.HZero ≃ₐ[k] P'.HZero :=
  AlgEquiv.ofBijective F.zeroHom (F.zeroHom_bijective_iff.mpr h)

#print axioms zero_trunc_class_bijective
#print axioms zeroHom_mk
#print axioms zeroHom_comp
#print axioms zeroEquiv
end StrictDG
end HigherReconstruction.HHBarMap.DGSide


