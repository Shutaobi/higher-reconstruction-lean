import HigherReconstruction.PeifferOrdinaryTransport

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift.OriginalReductionPC.FullDualHH
open HigherReconstruction.FixedPhi
universe u

section Read
variable {k C A X V : Type u} [Field k] [CommRing C] [Ring A] [Algebra k A]
    [AddCommGroup X] [AddCommGroup V] [Module k X] [Module k V] [Module C X]

/-- Transfer only the auxiliary central action; the additive structure and
the k-vector-space structure on the target are NOT replaced. -/
def centreRead53 (C : Type u) [CommRing C] [Module C X] (j : X ≃ₗ[k] V) : Module C V where
  smul c v := j (c • j.symm v)
  one_smul v := (congrArg j (one_smul C (j.symm v))).trans (j.apply_symm_apply v)
  mul_smul c d v := by
    change j ((c*d) • j.symm v) = j (c • j.symm (j (d • j.symm v)))
    rw [j.symm_apply_apply,mul_smul]
  smul_add c v w := by
    change j (c • j.symm (v+w)) = j (c • j.symm v) + j (c • j.symm w)
    rw [map_add j.symm,smul_add,map_add j]
  smul_zero c := by
    change j (c • j.symm 0) = 0
    rw [map_zero j.symm,smul_zero,map_zero j]
  add_smul c d v := (congrArg j (add_smul c d (j.symm v))).trans (map_add j _ _)
  zero_smul v := (congrArg j (zero_smul C (j.symm v))).trans (map_zero j)

def centreComm53 (C : Type u) [CommRing C] [Module C X] [SMulCommClass C k X]
    (j : X ≃ₗ[k] V) : letI := centreRead53 C j; SMulCommClass C k V := by
  letI := centreRead53 C j
  refine ⟨fun c r v => ?_⟩
  change j (c • j.symm (r • v)) = r • j (c • j.symm v)
  exact (congrArg (fun x : X => j (c • x)) (map_smul j.symm r v)).trans
    ((congrArg j (smul_comm c r (j.symm v))).trans (map_smul j r _))

def actionsRead53 (a : _root_.HigherReconstruction.FixedPhi.Actions k C A X) (j : X ≃ₗ[k] V) :
    letI := centreRead53 C j; _root_.HigherReconstruction.FixedPhi.Actions k C A V := by
  letI := centreRead53 C j
  exact {
    L := (j.arrowCongr j).toLinearMap.comp a.L
    R := ((LinearEquiv.refl k A).arrowCongr j).toLinearMap.comp (a.R.comp j.symm.toLinearMap)
    L_one := fun v => (congrArg j (a.L_one _)).trans (j.apply_symm_apply v)
    R_one := fun v => (congrArg j (a.R_one _)).trans (j.apply_symm_apply v)
    L_mul := by
      intro x y v
      change j (a.L (x*y) (j.symm v)) = j (a.L x (j.symm (j (a.L y (j.symm v)))))
      rw [j.symm_apply_apply,a.L_mul]
    R_mul := by
      intro v x y
      change j (a.R (j.symm v) (x*y)) = j (a.R (j.symm (j (a.R (j.symm v) x))) y)
      rw [j.symm_apply_apply,a.R_mul]
    LR := by
      intro x v y
      change j (a.L x (j.symm (j (a.R (j.symm v) y)))) = j (a.R (j.symm (j (a.L x (j.symm v)))) y)
      rw [j.symm_apply_apply,j.symm_apply_apply,a.LR]
    L_c := by
      intro c x v
      change j (a.L x (j.symm (j (c • j.symm v)))) = j (c • j.symm (j (a.L x (j.symm v))))
      rw [j.symm_apply_apply,j.symm_apply_apply,a.L_c]
    R_c := by
      intro c v x
      change j (a.R (j.symm (j (c • j.symm v))) x) = j (c • j.symm (j (a.R (j.symm v) x)))
      rw [j.symm_apply_apply,j.symm_apply_apply,a.R_c] }

def changeRead53 (a : _root_.HigherReconstruction.FixedPhi.Actions k C A X) (j : X ≃ₗ[k] V) :
    letI := centreRead53 C j; _root_.HigherReconstruction.FixedPhi.Change a (actionsRead53 (A:=A) (X:=X) (V:=V) a j) (AlgEquiv.refl : A ≃ₐ[k] A) := by
  letI := centreRead53 C j
  exact {
    centre := RingEquiv.refl C
    coeff := {
      e := j.toAddEquiv
      left := by intro x v; change j (a.L x v) = j (a.L x (j.symm (j v))); rw [j.symm_apply_apply]
      right := by intro v x; change j (a.R v x) = j (a.R (j.symm (j v)) x); rw [j.symm_apply_apply] }
    kcomm := fun r v => map_smul j r v
    ccomm := by intro c v; change j (c • v) = j (c • j.symm (j v)); rw [j.symm_apply_apply] }

variable [SMulCommClass C k X]

/-- The entire word/differential/quotient assertion is formed over abstract
carriers once, without normalizing a geometric chart or its localization. -/
def OrdinaryReadLaws53 (a : _root_.HigherReconstruction.FixedPhi.Actions k C A X)
    (j : X ≃ₗ[k] V) : Prop :=
  letI := centreRead53 C j
  letI := centreComm53 C j
  let b : _root_.HigherReconstruction.FixedPhi.Actions k C A V :=
    actionsRead53 (A:=A) (X:=X) (V:=V) a j
  let c : _root_.HigherReconstruction.FixedPhi.Change a b (AlgEquiv.refl : A ≃ₐ[k] A) :=
    changeRead53 (A:=A) (X:=X) (V:=V) a j
  (∀ (f : List A → X) (w : List A), Ordinary.push c f w = j (f w)) ∧
    (∀ f, Ordinary.push c (Ordinary.d a f) = Ordinary.d b (Ordinary.push c f)) ∧
    (∀ n, Ordinary.bounds a n ≤ (Ordinary.bounds b n).comap (Ordinary.pushCycle c n)) ∧
    ∀ n (x : Ordinary.cycles a n), Ordinary.transport c n (Ordinary.classOf a n x) =
      Ordinary.classOf b n (Ordinary.pushCycle c n x)

theorem readOrdinaryLaws53 (a : _root_.HigherReconstruction.FixedPhi.Actions k C A X)
    (j : X ≃ₗ[k] V) : OrdinaryReadLaws53 a j := by
  letI := centreRead53 C j
  letI := centreComm53 C j
  let b : _root_.HigherReconstruction.FixedPhi.Actions k C A V :=
    actionsRead53 (A:=A) (X:=X) (V:=V) a j
  let c : _root_.HigherReconstruction.FixedPhi.Change a b (AlgEquiv.refl : A ≃ₐ[k] A) :=
    changeRead53 (A:=A) (X:=X) (V:=V) a j
  refine ⟨?_,Ordinary.push_d c,Ordinary.push_bound c,Ordinary.transport_class c⟩
  intro f w
  change j (f (w.map (AlgEquiv.refl : A ≃ₐ[k] A).symm)) = j (f w)
  exact congrArg (fun u : List A => j (f u)) (show w.map (AlgEquiv.refl : A ≃ₐ[k] A).symm = w by simp)
end Read

#print axioms centreRead53
#print axioms actionsRead53
#print axioms changeRead53
#print axioms readOrdinaryLaws53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift.OriginalReductionPC.FullDualHH
end
