import HigherReconstruction.PaperJoins.Sec051OriginalMCMUnreducedCechPair
import HigherReconstruction.PaperJoins.Sec051OriginalUnreducedCentreRadicalParameter

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport CechSupport.Lift.OriginalReductionPC
attribute [local instance] Standard.stable_finite Series.isLocal Series.isNoetherian
universe u

abbrev centreJac51 (R A : Type u) [CommRing R] [Ring A] [Algebra R A] :=
  (⊥ : Ideal (Subalgebra.center R A)).jacobson
abbrev centrePrincipal51 (R A : Type u) [CommRing R] [Ring A] [Algebra R A] (t : R) :=
  Ideal.span ({algebraMap R (Subalgebra.center R A) t} : Set (Subalgebra.center R A))

section Cech
variable (k R A : Type u) [Field k] [CommRing R] [Algebra k R] [Ring A] [Algebra R A]
    (t : R)

/-- The k-structure used by the formal fraction comparison; no completion is
imposed on the dual. -/
def cechKModule51 : Module k (Loc.H t A) :=
  Module.compHom (Loc.H t A) (algebraMap k R)
attribute [local instance] cechKModule51

/-- This is the full dual of the two-term Čech cokernel itself. It is NOT
a new definition of mathlib's Ext-colimit local cohomology. -/
abbrev originalCechOmega51 := Loc.H t A →ₗ[k] k

def cechMap51 (g : Module.End R A) : Module.End k (Loc.H t A) where
  toFun := Loc.onH t A g
  map_add' := map_add _
  map_smul' c x := map_smul (Loc.onH t A g) (algebraMap k R c) x

def cechDualAct51 (g : Module.End R A) : Module.End k (originalCechOmega51 k R A t) where
  toFun w := w.comp (cechMap51 k R A t g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end Cech

attribute [local instance] cechKModule51

section TransportEnd
variable {k A D V : Type u} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]
    [Algebra (O k) D] [IsScalarTower k (O k) D] [AddCommGroup V] [Module k V]

/-- Precisely endomorphisms commuting separately with the two actual actions;
no transported algebra structure is built into this definition. -/
abbrev bothEnd51 (k : Type u) [Field k] {A V : Type u} [AddCommGroup V] [Module k V]
    (L R : A → Module.End k V) : Subalgebra k (Module.End k V) :=
  Subalgebra.centralizer k (Set.range L ∪ Set.range R)

omit [Ring A] [Algebra k A] in
theorem memBoth51 (L R : A → Module.End k V) (f : Module.End k V) :
    f ∈ bothEnd51 k L R ↔
      (∀ a x, f (L a x) = L a (f x)) ∧ (∀ a x, f (R a x) = R a (f x)) := by
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro h
    exact ⟨fun a x => (LinearMap.congr_fun (h _ (Or.inl ⟨a,rfl⟩)) x).symm,
      fun a x => (LinearMap.congr_fun (h _ (Or.inr ⟨a,rfl⟩)) x).symm⟩
  · rintro ⟨hl,hr⟩ g (⟨a,rfl⟩ | ⟨a,rfl⟩)
    · exact LinearMap.ext fun x => (hl a x).symm
    · exact LinearMap.ext fun x => (hr a x).symm

def endOnIntrinsic51 (P : Parameter k A D) (j : Omega k D ≃ₗ[k] V)
    (L R : A → Module.End k V)
    (hl : ∀ a w, j (P.actions.left a w) = L a (j w))
    (hr : ∀ a w, j (P.actions.right w a) = R a (j w)) :
    bothEnd51 k L R ≃ₐ[k] bimoduleEnd P.actions := by
  let c : Module.End k (Omega k D) ≃ₐ[k] Module.End k V :=
    AlgEquiv.ofLinearEquiv (j.arrowCongr j)
      (LinearMap.ext fun x => j.apply_symm_apply x)
      (fun v w => LinearMap.ext fun x => by
        change j (v (w (j.symm x))) = j (v (j.symm (j (w (j.symm x)))))
        rw [j.symm_apply_apply])
  have ev (f : Module.End k (Omega k D)) (w) : c f (j w) = j (f w) :=
    congrArg (fun m => j (f m)) (j.symm_apply_apply w)
  have back (f : Module.End k V) (w) : j (c.symm f w) = f (j w) :=
    (ev (c.symm f) w).symm.trans (LinearMap.congr_fun (c.apply_symm_apply f) (j w))
  have all : (bimoduleEnd P.actions).map c.toAlgHom = bothEnd51 k L R := by
    ext f
    constructor
    · rintro ⟨g,hg,rfl⟩
      apply (memBoth51 L R _).mpr
      constructor
      · intro a x
        obtain ⟨w,rfl⟩ := j.surjective x
        change c g (L a (j w)) = L a (c g (j w))
        rw [←hl,ev,ev]
        have hgw : g (P.actions.left a w) = P.actions.left a (g w) := hg.1 a w
        exact (congrArg j hgw).trans (hl a (g w))
      · intro a x
        obtain ⟨w,rfl⟩ := j.surjective x
        change c g (R a (j w)) = R a (c g (j w))
        rw [←hr,ev,ev]
        have hgw : g (P.actions.right w a) = P.actions.right (g w) a := hg.2 w a
        exact (congrArg j hgw).trans (hr a (g w))
    · intro hf
      obtain ⟨hfL,hfR⟩ := (memBoth51 L R _).mp hf
      refine ⟨c.symm f,?_,c.apply_symm_apply f⟩
      constructor
      · intro a w
        apply j.injective
        change j (c.symm f (P.actions.left a w)) = j (P.actions.left a (c.symm f w))
        rw [back,hl,hl,back,hfL]
      · intro w a
        apply j.injective
        change j (c.symm f (P.actions.right w a)) = j (P.actions.right (c.symm f w) a)
        rw [back,hr,hr,back,hfR]
  exact (Subalgebra.equivOfEq _ _ all.symm).trans (c.subalgebraMap _).symm
end TransportEnd


#print axioms endOnIntrinsic51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
