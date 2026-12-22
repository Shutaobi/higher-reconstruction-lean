import HigherReconstruction.DiagonalBRTVLiteralOrlovTwoTerm31
import Mathlib.Algebra.Module.Projective

/-! Lifts of actual ordinary maps between literal cokernels, at both
parity blocks. The compatibility with d₀ is forced by injectivity of
the actual target d₁, not imposed as a separate input. -/

noncomputable section
universe u
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
variable {B : Type u} [CommRing B] {f : B}
set_option maxHeartbeats 850000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem cokerMap_lift_blocks31 (Q T : Factor B f)
    (hnz : Function.Injective (fun p : B => f*p)) (g : Q.cok →ₗ[B] T.cok) :
    ∃ (e : Q.size.part B 0 →ₗ[B] T.size.part B 0)
      (o : Q.size.part B (-1) →ₗ[B] T.size.part B (-1)),
      (∀ z, (LinearMap.range T.d₁).mkQ (e z) = g ((LinearMap.range Q.d₁).mkQ z)) ∧
      (∀ z, e (Q.d₁ z) = T.d₁ (o z)) ∧
      (∀ z, o (Q.d₀ z) = T.d₀ (e z)) := by
  letI : Module.Free B (Q.size.part B 0) := Q.free 0
  let q : Q.size.part B 0 →ₗ[B] Q.cok := (LinearMap.range Q.d₁).mkQ
  let t : T.size.part B 0 →ₗ[B] T.cok := (LinearMap.range T.d₁).mkQ
  obtain ⟨e,he⟩ := Module.projective_lifting_property t (g.comp q) (LinearMap.range T.d₁).mkQ_surjective
  have heval (z : Q.size.part B 0) : t (e z) = g (q z) :=
    congrArg (fun y : Q.size.part B 0 →ₗ[B] T.cok => y z) he
  have hrange (z : Q.size.part B (-1)) : (e.comp Q.d₁) z ∈ Set.range T.d₁ := by
    have hz : q (Q.d₁ z) = 0 :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range Q.d₁)).2 ⟨z,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero (LinearMap.range T.d₁)).1
    exact (heval (Q.d₁ z)).trans ((congrArg g hz).trans (map_zero g))
  have hinj := T.oddToEven_injective31 hnz
  let o := (e.comp Q.d₁).codLift T.d₁ hinj hrange
  have hoval (z : Q.size.part B (-1)) : T.d₁ (o z) = e (Q.d₁ z) :=
    congrArg (fun y : Q.size.part B (-1) →ₗ[B] T.size.part B 0 => y z)
      (LinearMap.comp_codLift (e.comp Q.d₁) T.d₁ hinj hrange)
  refine ⟨e,o,heval,fun z => (hoval z).symm,?_⟩
  intro z
  apply hinj
  calc
    T.d₁ (o (Q.d₀ z)) = e (Q.d₁ (Q.d₀ z)) := hoval (Q.d₀ z)
    _ = f • e z := by rw [Q.even,map_smul]
    _ = T.d₁ (T.d₀ (e z)) := (T.even (e z)).symm

/-- Zero as an ordinary cokernel map is already a homotopy. This is the
single nonzero block h₀ of a literal parity degree -1 homotopy. -/
theorem cokerMap_zero_blockHomotopy31 (Q T : Factor B f)
    (hnz : Function.Injective (fun p : B => f*p))
    (e : Q.size.part B 0 →ₗ[B] T.size.part B 0)
    (o : Q.size.part B (-1) →ₗ[B] T.size.part B (-1))
    (hd : ∀ z, e (Q.d₁ z) = T.d₁ (o z))
    (hz : ∀ z, (LinearMap.range T.d₁).mkQ (e z) = 0) :
    ∃ h₀ : Q.size.part B 0 →ₗ[B] T.size.part B (-1),
      (∀ z, e z = T.d₁ (h₀ z)) ∧
      (∀ z, o z = h₀ (Q.d₁ z)) := by
  have hi := T.oddToEven_injective31 hnz
  have hrange (z : Q.size.part B 0) : e z ∈ Set.range T.d₁ :=
    (Submodule.Quotient.mk_eq_zero (LinearMap.range T.d₁)).1 (hz z)
  let h₀ := e.codLift T.d₁ hi hrange
  have hval (z : Q.size.part B 0) : T.d₁ (h₀ z) = e z :=
    congrArg (fun l : Q.size.part B 0 →ₗ[B] T.size.part B 0 => l z)
      (LinearMap.comp_codLift e T.d₁ hi hrange)
  refine ⟨h₀,fun z => (hval z).symm,?_⟩
  intro z
  exact hi ((hd z).symm.trans (hval (Q.d₁ z)).symm)

#print axioms cokerMap_lift_blocks31
#print axioms cokerMap_zero_blockHomotopy31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxHeartbeats 850000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def cokerMapPRead31 (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) :
    Q.down.cok →ₗ[P k I] T.down.cok where
  toFun z := g z
  map_add' z w := g.map_add z w
  map_smul' a z := by
    calc
      _ = g (s.π a • (show (s.entryCok Q.down).M from z)) :=
        congrArg g (s.descended Q.down.killed a z).symm
      _ = s.π a • g z := g.map_smul (s.π a) z
      _ = _ := s.descended T.down.killed a (g z)

theorem originalCokerMap_lift_blocks31 (hnz : Function.Injective (fun p : P k I => F*p))
    (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) :
    ∃ (e : Q.down.size.part (P k I) 0 →ₗ[P k I] T.down.size.part (P k I) 0)
      (o : Q.down.size.part (P k I) (-1) →ₗ[P k I] T.down.size.part (P k I) (-1)),
      (∀ z, (LinearMap.range T.down.d₁).mkQ (e z) = g ((LinearMap.range Q.down.d₁).mkQ z)) ∧
      (∀ z, e (Q.down.d₁ z) = T.down.d₁ (o z)) ∧
      (∀ z, o (Q.down.d₀ z) = T.down.d₀ (e z)) :=
  Q.down.cokerMap_lift_blocks31 T.down hnz (cokerMapPRead31 s g)

#print axioms cokerMapPRead31
#print axioms originalCokerMap_lift_blocks31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
