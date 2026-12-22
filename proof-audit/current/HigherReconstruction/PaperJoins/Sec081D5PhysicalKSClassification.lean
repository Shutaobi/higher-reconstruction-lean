import HigherReconstruction.HKAction
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open Edge Disk GenericDoubleRoot Singular Affine Cech BalancedModel
open FiniteQuotient FiniteQuotient.Standard Fibre.McKay
universe u v

local notation "V₅" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Moment.V

/-- The original numerical residue characters distinguish split components.
At the geometric use they are coordinate projections of the degree-zero
quotient of the completed opposite/ordinary basic algebra (ordinary here). -/
theorem separatedPhysicalCorners22 {I : Type v} [DecidableEq I]
    {R k W : Type u} [CommRing R] [Field k] [AddCommGroup W] [Module R W]
    (P : I → Type u) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (inc : ∀ i, P i →ₗ[R] W) (pr : ∀ i, W →ₗ[R] P i)
    (split : ∀ i, (pr i).comp (inc i) = LinearMap.id)
    (c : I → (Module.End R W →+* k))
    (read : ∀ i j, c i ((inc j).comp (pr j)) = if i = j then 1 else 0)
    {i j : I} (e : P i ≃ₗ[R] P j) : i = j := by
  let a : Module.End R W := (inc j).comp (e.toLinearMap.comp (pr i))
  let b : Module.End R W := (inc i).comp (e.symm.toLinearMap.comp (pr j))
  have ab : a*b = (inc j).comp (pr j) := by
    apply LinearMap.ext
    intro x
    change inc j (e (pr i (inc i (e.symm (pr j x))))) = inc j (pr j x)
    have h : pr i (inc i (e.symm (pr j x))) = e.symm (pr j x) :=
      DFunLike.congr_fun (split i) _
    rw [h,e.apply_symm_apply]
  have ba : b*a = (inc i).comp (pr i) := by
    apply LinearMap.ext
    intro x
    change inc i (e.symm (pr j (inc j (e (pr i x))))) = inc i (pr i x)
    have h : pr j (inc j (e (pr i x))) = e (pr i x) :=
      DFunLike.congr_fun (split j) _
    rw [h,e.symm_apply_apply]
  by_contra hne
  have h : c i ((inc i).comp (pr i)) = c i ((inc j).comp (pr j)) := calc
    _ = c i (b*a) := congrArg (c i) ba.symm
    _ = c i (a*b) := by rw [map_mul,map_mul,mul_comm]
    _ = _ := congrArg (c i) ab
  rw [read i i,if_pos rfl,read i j,if_neg hne] at h
  exact one_ne_zero h

/-- Operational indecomposability supplied by the local End of an actual
nonfree vertex. Unlike a guessed mark, this mentions no standard label. -/
def NoSplit22 (R P : Type u) [CommRing R] [AddCommGroup P] [Module R P] : Prop :=
  ∀ {L H : Type u} [AddCommGroup L] [Module R L] [AddCommGroup H] [Module R H],
    (P ≃ₗ[R] L × H) → Subsingleton L ∨ Subsingleton H

/-- Look up an indecomposable nonfree geometric component *in the native Form*.
No selected isomorphism to a specified irreducible is an input. -/
private theorem atomInForm22 {R : Type u} [CommRing R] [IsLocalRing R]
    {S : V₅ → Type u} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)]
    {P M : Type u} [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    (nf : ¬ Module.Free R P) (atom : NoSplit22 R P)
    {l : List V₅} (h : Form R S M l) :
    (P ≃ₗ[R] M) → ∃ k, Nonempty (P ≃ₗ[R] S k) := by
  induction h with
  | free => intro e; exact (nf (Module.Free.of_equiv e.symm)).elim
  | term i => intro e; exact ⟨i,⟨e⟩⟩
  | prod _ _ ihL ihR =>
    intro e
    rcases atom e with hL|hR
    · letI := @uniqueOfSubsingleton _ hL 0
      exact ihR (e.trans LinearEquiv.uniqueProd)
    · letI := @uniqueOfSubsingleton _ hR 0
      exact ihL (e.trans LinearEquiv.prodUnique)
  | via f _ ih => intro e; exact ih (e.trans f.symm)

/-- Transport just the four constructors of HJList; no new multiplicity,
direct-sum convention or free label. -/
private theorem retagForm22 {R : Type u} [CommRing R] [IsLocalRing R]
    {A S : V₅ → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)]
    (q : V₅ → V₅) (atLabel : ∀ i, A i ≃ₗ[R] S (q i))
    {M : Type u} [AddCommGroup M] [Module R M] {l : List V₅}
    (h : Form R A M l) : Form R S M (l.map q) := by
  induction h with
  | free => exact Form.free _
  | term i => exact Form.via (atLabel i).symm (Form.term (q i))
  | prod _ _ ihL ihR => simpa only [List.map_append] using (Form.prod ihL ihR)
  | via e _ ih => exact Form.via e ih

/-- One known ordinary (unmarked) ADE classification and the actual geometric
split/nonfree/locality data produce Classification on the physical modules.
A parameter in S need not have the same name as its physical vertex; the
comparison is chosen here, not required from the caller. -/
theorem classifyOriginalCorners22 {R k W : Type u} [CommRing R] [IsLocalRing R]
    [Field k] [AddCommGroup W] [Module R W]
    (P : Option V₅ → Type u) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (inc : ∀ i, P i →ₗ[R] W) (pr : ∀ i, W →ₗ[R] P i)
    (split : ∀ i, (pr i).comp (inc i) = LinearMap.id)
    (c : Option V₅ → (Module.End R W →+* k))
    (read : ∀ i j, c i ((inc j).comp (pr j)) = if i = j then 1 else 0)
    (fin : ∀ i, Module.Finite R (P (some i)))
    (dep : ∀ i, _root_.HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.AtLeast R (P (some i)) 2)
    (nf : ∀ i, ¬ Module.Free R (P (some i))) (atom : ∀ i, NoSplit22 R (P (some i)))
    (S : V₅ → Type u) [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)]
    (std : Classification R S) : Classification R (fun i => P (some i)) := by
  classical
  have hit (i : V₅) : ∃ k, Nonempty (P (some i) ≃ₗ[R] S k) := by
    letI := fin i
    obtain ⟨l,h⟩ := std.decompose (P (some i)) (dep i)
    exact atomInForm22 (nf i) (atom i) h (LinearEquiv.refl R _)
  let q (i : V₅) : V₅ := (hit i).choose
  let E (i : V₅) : P (some i) ≃ₗ[R] S (q i) := Classical.choice (hit i).choose_spec
  have hq : Function.Injective q := by
    intro i j hij
    have e : P (some i) ≃ₗ[R] S (q j) := by rw [← hij]; exact E i
    exact Option.some.inj (separatedPhysicalCorners22 P inc pr split c read (e.trans (E j).symm))
  let τ : Equiv.Perm V₅ := Equiv.ofBijective q (Finite.injective_iff_bijective.mp hq)
  have forward (i : V₅) : P (some i) ≃ₗ[R] S (τ i) := E i
  let familyTransport {i j : V₅} (e : i = j) : S i ≃ₗ[R] S j := by
    cases e
    exact LinearEquiv.refl R _
  have backward (j : V₅) : S j ≃ₗ[R] P (some (τ.symm j)) :=
    (familyTransport (i := τ (τ.symm j)) (j := j) (τ.apply_symm_apply j)).symm.trans
      (forward (τ.symm j)).symm
  refine ⟨fin,dep,?_,?_⟩
  · intro M _ _ _ depth
    obtain ⟨l,h⟩ := std.decompose M depth
    exact ⟨l.map τ.symm,retagForm22 τ.symm backward h⟩
  · intro M _ _ l r hl hr
    have h : (l.map τ).Perm (r.map τ) := std.unique M _ _
      (retagForm22 τ forward hl) (retagForm22 τ forward hr)
    simpa only [List.map_map,Equiv.symm_comp_self,List.map_id] using h.map τ.symm

#print axioms separatedPhysicalCorners22
#print axioms classifyOriginalCorners22
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
end
