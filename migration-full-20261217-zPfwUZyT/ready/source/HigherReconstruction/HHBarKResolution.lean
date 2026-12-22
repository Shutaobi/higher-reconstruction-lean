import HigherReconstruction.HHBarObjects

/-!
# §4: independent right-Q K-projective resolutions of S

Neither an isomorphism to bar cohomology nor an Ext comparison is a field.
The augmentation is a homogeneous Q-linear chain map, with the literal
reflection of boundaries and lifting of cycles that say it is a quasi-
isomorphism to S in degree zero. K-projectivity is tested against arbitrary
acyclic dg targets, not assumed for the bar object constructed here.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


namespace Target

/-- Ordinary homogeneous right-Q-linear maps. -/
def GrMap (V : Target P X) (W : Target P Y) (p : ℤ) (f : X →ₗ[k] Y) : Prop :=
  (∀ z q, f (V.action.act q z) = W.action.act q (f z)) ∧
  ∀ i z, z ∈ V.weight i → f z ∈ W.weight (i+p)

def KProjective (V : Target P X) : Prop :=
  ∀ (Y : Type u) [AddCommGroup Y] [Module k Y] (W : Target P Y), W.Acyclic →
    ∀ (p : ℤ) (f : X →ₗ[k] Y), V.GrMap W p f →
      (∀ x, W.δ (f x) = koszulSign k p • f (V.δ x)) →
    ∃ g : X →ₗ[k] Y, V.GrMap W (p-1) g ∧
      ∀ x, W.δ (g x) - koszulSign k (p-1) • g (V.δ x) = f x

end Target

structure Resolution (P : DGSide M Q) (U : RightAct k R S) where
  X : Type u
  [add : AddCommGroup X]
  [moduleK : Module k X]
  dg : Target P X
  spans : (⨆ i, dg.weight i) = ⊤
  projective : dg.KProjective
  ε : X →ₗ[k] S
  homogeneous : dg.GrMap (concentrated P U) 0 ε
  chain : ∀ x, ε (dg.δ x) = 0
  lift : ∀ s, ∃ x ∈ dg.weight 0, dg.δ x = 0 ∧ ε x = s
  reflect : ∀ i x, x ∈ dg.weight i → dg.δ x = 0 → ε x = 0 →
    ∃ y ∈ dg.weight (i-1), dg.δ y = x

attribute [instance] Resolution.add Resolution.moduleK

theorem normal_spans (P : DGSide M Q) (S : Type u) [AddCommGroup S] [Module k S] :
    (⨆ i, normalWeight P S i) = ⊤ := by
  let L := ⨆ i, normalWeight P S i
  have e : L.mkQ.comp (degenerate M S Q).mkQ = 0 := by
    apply dg_free_ext P
    intro s w a
    rw [LinearMap.comp_apply,LinearMap.zero_apply,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact (le_iSup (normalWeight P S) _) (Normal.tensor_grade P s w a)
  apply top_unique
  intro z _
  induction z using Submodule.Quotient.induction_on with
  | _ z =>
    change (degenerate M S Q).mkQ z ∈ L
    rw [← Submodule.Quotient.mk_eq_zero]
    exact LinearMap.congr_fun e z

theorem normal_projective (P : DGSide M Q) (U : RightAct k R S) : (normalTarget P U).KProjective := by
  intro Y _ _ W acyclic p f hf closed
  have h : W.differential U p f = 0 := by
    apply LinearMap.ext
    intro z
    exact sub_eq_zero.mpr (closed z)
  obtain ⟨g,hg,e⟩ := W.kprojective U acyclic p f hf h
  exact ⟨g,hg,fun z => LinearMap.congr_fun e z⟩

noncomputable def normalResolution (P : DGSide M Q) (U : RightAct k R S) : Resolution P U where
  X := NormalTerm M S Q
  dg := normalTarget P U
  spans := normal_spans P S
  projective := normal_projective P U
  ε := normalAug P U
  homogeneous := normalAug_hom P U
  chain := normalAug_D P U
  lift s := ⟨normalInc M s,normalInc_grade P s,normalD_Inc P U s,normalAug_Inc P U s⟩
  reflect _ _ hz cycle aug := (normal_exact P U hz).mp ⟨cycle,aug⟩

namespace Resolution

variable (D : Resolution P U)

theorem ext_grade {f g : D.X →ₗ[k] T}
    (h : ∀ i x, x ∈ D.dg.weight i → f x = g x) : f = g := by
  have e : ⨆ i, D.dg.weight i ≤ LinearMap.ker (f-g) := by
    apply iSup_le
    intro i x hx
    exact sub_eq_zero.mpr (h i x hx)
  rw [D.spans] at e
  apply LinearMap.ext
  intro x
  exact sub_eq_zero.mp (show (f-g) x = 0 from e (show x ∈ (⊤:Submodule k D.X) from trivial))

theorem ε_act (x : D.X) (q : Q) :
    D.ε (D.dg.action.act q x) = U.act (P.π q) (D.ε x) :=
  D.homogeneous.1 x q

theorem ε_grade {i : ℤ} {x : D.X} (hx : x ∈ D.dg.weight i) :
    D.ε x ∈ (concentrated P U).weight i := by
  simpa only [add_zero] using D.homogeneous.2 i x hx

theorem ε_zero {i : ℤ} (hi : i ≠ 0) {x : D.X} (hx : x ∈ D.dg.weight i) : D.ε x = 0 := by
  have h := D.ε_grade hx
  change D.ε x ∈ (if i=0 then (⊤:Submodule k S) else ⊥) at h
  rwa [if_neg hi,Submodule.mem_bot] at h

end Resolution

#print axioms normal_spans
#print axioms normal_projective
#print axioms normalResolution
end HigherReconstruction.HHBarMap

