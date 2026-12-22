import HigherReconstruction.HHRebaseModel
import HigherReconstruction.HHPrimitiveFromDG

/-!
# A stage isomorphism with prescribed, not relabelled, H⁰

The forward identity on degree zero forces the inverse identity. Both
strict maps retain their original Taylor coefficients and bar equations.
The same construction works on the literal retained-letter stage.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


set_option maxHeartbeats 1150000 in
structure Iso (φ : R ≃ₐ[k] S) (M : Model k A R) (N : Model k B S) where
  f : Arrays k A B
  g : Arrays k B A
  e : f [] = 0
  e' : g [] = 0
  gr : Graded M.g N.g f
  gr' : Graded N.g M.g g
  st : Strict M.u N.u f
  st' : Strict N.u M.u g
  comm : N.b.comp (expand f) = (expand f).comp M.b
  comm' : M.b.comp (expand g) = (expand g).comp N.b
  inv : (expand g).comp (expand f) = LinearMap.id
  inv' : (expand f).comp (expand g) = LinearMap.id
  h0 : Realizes φ M N f

namespace Iso
variable {φ} (x : Iso φ M N)

def forward : Transition M (model φ N) :=
  ⟨x.f,x.gr,x.st,(realizes_iff φ _).mp x.h0,x.comm⟩

theorem back_proj : M.τ.comp (expand x.g) = (model φ N).τ := by
  have e := M.τ_expand (model φ N) x.gr x.forward.id0
  rw [← e,LinearMap.comp_assoc,x.inv',LinearMap.comp_id]

theorem inverse_h0 : Realizes φ.symm N M x.g := by
  intro b _
  have e := LinearMap.congr_fun x.back_proj (word [b])
  rw [Model.τ,LinearMap.comp_assoc,corestrict_expand,LinearMap.comp_apply,taylor_word,
      Model.τ_word] at e
  exact e

def backward : Transition (model φ N) M :=
  ⟨x.g,x.gr',x.st',x.inverse_h0,x.comm'⟩

theorem projection : N.proj.comp (unary x.f) = φ.toLinearMap.comp M.proj := by
  apply ext_letter
  intro a
  have e := LinearMap.congr_fun (M.τ_expand (model φ N) x.gr x.forward.id0) (word [a])
  rw [Model.τ,LinearMap.comp_assoc,corestrict_expand,LinearMap.comp_apply,taylor_word,
      Model.τ_word] at e
  rw [LinearMap.comp_apply,unary_single,LinearMap.comp_apply]
  exact (φ.apply_symm_apply _).symm.trans (congrArg φ e)

theorem unique (onto : Function.Surjective M.proj) (ψ : R ≃ₐ[k] S)
    (h : Realizes ψ M N x.f) : φ = ψ := by
  have e : φ.toLinearMap = ψ.toLinearMap :=
    proj_ext onto _ _ fun a ha => (x.h0 a ha).symm.trans (h a ha)
  exact AlgEquiv.ext fun u => LinearMap.congr_fun e u

end Iso

section Stage
variable {q : ℤ} (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
  (h : q ≤ -1) (f : Iso φ (Cut.model M m h) (Cut.model N n h))

theorem cut_eq : model φ (Cut.model N n h) = Cut.model (model φ N) n h := rfl

def frame : Frame M (model φ N) (q-1) :=
  Frame.fromStage m n h f.forward f.backward f.inv f.inv'

theorem stage_unique (coords : Function.Bijective M.zeroCoordinates) (ψ : R ≃ₐ[k] S)
    (hp : Realizes ψ (Cut.model M m h) (Cut.model N n h) f.f) : φ = ψ := by
  apply f.unique (Cut.proj_onto M m h ?_) ψ hp
  intro r
  obtain ⟨u,hu⟩ := coords.surjective r
  exact ⟨u.val,hu⟩

end Stage

variable {q : ℤ} (x : Frame M (model φ N) q)

def Extends : Prop := ∃ i : Iso φ M N,
    (stage N.g (q+1)).comp (expand i.f) = zeroLift N.g q x.f.f ∧
    (stage M.g (q+1)).comp (expand i.g) = zeroLift M.g q x.g.f

theorem extends_iff : Extends φ x ↔ ExtendsPair x := by
  constructor
  · rintro ⟨u,h,g⟩
    exact ⟨u.forward,u.backward,u.e,u.e',u.inv,u.inv',h,g⟩
  · rintro ⟨u,v,e,e',i,j,h,g⟩
    exact ⟨⟨u.f,v.f,e,e',u.grade,v.grade,u.strict,v.strict,u.amap,v.amap,i,j,
      (realizes_iff φ _).mpr u.id0⟩,h,g⟩

end HigherReconstruction.HHPrimitive.Rebase
