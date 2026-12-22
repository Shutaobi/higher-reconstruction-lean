import HigherReconstruction.MoserJetCyclicQuotient

/-!
# Descended cyclic action and its restriction maps

Both maps descend from honest multiplicative linear maps. We verify
their preservation of each commutator generator, not a postulated
action on opaque orbit types.
-/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

variable {k X : Type*} [Field k] {m n : ℕ}

namespace JetEndo

theorem linear_comm (F : JetEndo k X n) (P Q : JetVec k X n) :
    F.linear (jetComm P Q) = jetComm (F.linear P) (F.linear Q) := by
  unfold jetComm
  rw [map_sub]
  have e (U V : JetVec k X n) :
      F.linear (jProduct U V) = jProduct (F.linear U) (F.linear V) := F.mul U V
  rw [e, e]

theorem linear_preserves_comms (F : JetEndo k X n) :
    trueJetComms k X n ≤ (trueJetComms k X n).comap F.linear := by
  apply Submodule.span_le.mpr
  rintro _ ⟨P,Q,rfl⟩
  change F.linear (jetComm P Q) ∈ trueJetComms k X n
  rw [F.linear_comm]
  exact jetComm_mem _ _

def cyclicLinear (F : JetEndo k X n) : Module.End k (CyclicJet k X n) :=
  (trueJetComms k X n).mapQ (trueJetComms k X n) F.linear F.linear_preserves_comms

@[simp] theorem cyclicLinear_proj (F : JetEndo k X n) (P : JetVec k X n) :
    F.cyclicLinear (cyclicProj k X n P) = cyclicProj k X n (F.linear P) := rfl

theorem cyclicLinear_comp (F G : JetEndo k X n) :
    (F.comp G).cyclicLinear = F.cyclicLinear * G.cyclicLinear := by
  apply LinearMap.ext
  intro z
  obtain ⟨P,rfl⟩ := cyclicProj_surj z
  simp only [Module.End.mul_apply, cyclicLinear_proj]
  rfl

theorem cyclicLinear_ident : (ident k X n).cyclicLinear = 1 := by
  apply LinearMap.ext
  intro z
  obtain ⟨P,rfl⟩ := cyclicProj_surj z
  rw [cyclicLinear_proj]
  rfl

end JetEndo

namespace JetAut

/-- The actual representation of the point group on cyclic jets. -/
def cyclicHom (k X : Type*) [Field k] (n : ℕ) : JetAut k X n →* Module.End k (CyclicJet k X n) where
  toFun F := F.val.cyclicLinear
  map_one' := JetEndo.cyclicLinear_ident
  map_mul' F G := F.val.cyclicLinear_comp G.val

instance cyclicAction (k X : Type*) [Field k] (n : ℕ) :
    MulAction (JetAut k X n) (CyclicJet k X n) where
  smul := fun g c => cyclicHom k X n g c
  one_smul c := by
    change cyclicHom k X n 1 c = c
    rw [map_one, Module.End.one_apply]
  mul_smul F G c := by
    change cyclicHom k X n (F*G) c =
      cyclicHom k X n F (cyclicHom k X n G c)
    rw [map_mul, Module.End.mul_apply]

@[simp] theorem cyclic_action_proj (F : JetAut k X n) (P : JetVec k X n) :
    F • cyclicProj k X n P = cyclicProj k X n (F.run P) := rfl

end JetAut

def restLinear (h : n ≤ m) : JetVec k X m →ₗ[k] JetVec k X n where
  toFun := rest h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restLinear_comm (h : n ≤ m) (P Q : JetVec k X m) :
    restLinear h (jetComm P Q) = jetComm (restLinear h P) (restLinear h Q) := by
  unfold jetComm
  rw [map_sub]
  have e (U V : JetVec k X m) :
      restLinear h (jProduct U V) = jProduct (restLinear h U) (restLinear h V) := rest_mul h U V
  rw [e, e]

theorem rest_preserves_comms (h : n ≤ m) :
    trueJetComms k X m ≤ (trueJetComms k X n).comap (restLinear h) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨P,Q,rfl⟩
  change restLinear h (jetComm P Q) ∈ trueJetComms k X n
  rw [restLinear_comm]
  exact jetComm_mem _ _

def cyclicRest (h : n ≤ m) : CyclicJet k X m →ₗ[k] CyclicJet k X n :=
  (trueJetComms k X m).mapQ (trueJetComms k X n) (restLinear h) (rest_preserves_comms h)

@[simp] theorem cyclicRest_proj (h : n ≤ m) (P : JetVec k X m) :
    cyclicRest h (cyclicProj k X m P) = cyclicProj k X n (rest h P) := rfl

theorem cyclicRest_surj (h : n ≤ m) :
    Function.Surjective (cyclicRest (k := k) (X := X) h) := by
  intro c
  obtain ⟨Q,rfl⟩ := cyclicProj_surj c
  obtain ⟨P,rfl⟩ := rest_surj h Q
  exact ⟨cyclicProj k X m P, cyclicRest_proj h P⟩

theorem cyclicRest_action (h : n ≤ m) (F : JetAut k X m) (c : CyclicJet k X m) :
    cyclicRest h (F • c) = JetAut.drop h F • cyclicRest h c := by
  obtain ⟨P,rfl⟩ := cyclicProj_surj c
  simp only [JetAut.cyclic_action_proj, cyclicRest_proj, JetAut.drop_run]

theorem cyclicRest_trans {j : ℕ} (h : n ≤ j) (e : j ≤ m) (c : CyclicJet k X m) :
    cyclicRest h (cyclicRest e c) = cyclicRest (h.trans e) c := by
  obtain ⟨P,rfl⟩ := cyclicProj_surj c
  simp only [cyclicRest_proj, rest_comp]

def cyclicCut (n : ℕ) (P : WordSeries k X) : CyclicJet k X n := cyclicProj k X n (trunc n P)

@[simp] theorem cyclicRest_cut (h : n ≤ m) (P : WordSeries k X) :
    cyclicRest h (cyclicCut m P) = cyclicCut n P := rfl

/-- Coherent finite cyclic transporters produce the expected result in
the completed cyclic quotient. This does not choose a compatible
family from the separate existence of transporters at each order. -/
theorem cyclic_transport_limit [Fintype X] (A : ∀ n, JetAut k X n)
    (compat : ∀ n, JetAut.drop (Nat.le_succ n) (A (n+1)) = A n)
    (W V : WordSeries k X) (hwv : ∀ n, A n • cyclicCut n W = cyclicCut n V) :
    ArrowApprox (fun _ : X => 1) (allComms k (fun _ : X => 1))
      (((JetTower.ofAutSteps A compat).toEquiv W).val - V.val) := by
  apply (JetTower.ofAutSteps A compat).transports (fun _ => Nat.zero_lt_one) W V
  intro n d
  have e := hwv n
  rw [cyclicCut, cyclicCut, JetAut.cyclic_action_proj, cyclicProj_eq_iff] at e
  exact e d

#print axioms JetEndo.linear_comm
#print axioms JetEndo.linear_preserves_comms
#print axioms JetAut.cyclicHom
#print axioms JetAut.cyclicAction
#print axioms rest_preserves_comms
#print axioms cyclicRest_action
#print axioms cyclicRest_trans
#print axioms cyclic_transport_limit

end HigherReconstruction.Moser.InverseLimit

