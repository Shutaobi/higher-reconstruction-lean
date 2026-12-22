import HigherReconstruction.HJClass
import HigherReconstruction.PeifferNodeBasic
import Mathlib.Algebra.Module.PUnit
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Perm.Basic

/-!
Transport of the ordinary six-type census to the actual five nonfree
modules. The external inputs speak only about the independent six
covariants (including the trivial representation); no classification,
count, uniqueness or comparison for the native family is an input.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.Census

open HigherReconstruction.ResidueDual.Node
open FiniteQuotient.Recognition.Periodic
universe u
variable {R : Type u} [CommRing R]
variable (B : Fin 5 → Type u) [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]

def Atom (R : Type u) (B : Fin 5 → Type u) : Option (Fin 5) → Type u
  | none => R
  | some j => B j

instance atomAdd (j : Option (Fin 5)) : AddCommGroup (Atom R B j) := by
  cases j with
  | none => exact inferInstanceAs (AddCommGroup R)
  | some j => exact inferInstanceAs (AddCommGroup (B j))

instance atomModule (j : Option (Fin 5)) : Module R (Atom R B j) := by
  cases j with
  | none => exact inferInstanceAs (Module R R)
  | some j => exact inferInstanceAs (Module R (B j))

def Fold (R : Type u) (B : Fin 5 → Type u) : List (Option (Fin 5)) → Type u
  | [] => PUnit
  | j :: l => Atom R B j × Fold R B l

instance foldAdd (l : List (Option (Fin 5))) : AddCommGroup (Fold R B l) := by
  induction l with
  | nil => exact inferInstanceAs (AddCommGroup PUnit)
  | cons j l h =>
    letI := h
    exact inferInstanceAs (AddCommGroup (Atom R B j × Fold R B l))

instance foldModule (l : List (Option (Fin 5))) : Module R (Fold R B l) := by
  induction l with
  | nil => exact inferInstanceAs (Module R PUnit)
  | cons j l h =>
    letI := h
    exact inferInstanceAs (Module R (Atom R B j × Fold R B l))

private def foldAppend (l r : List (Option (Fin 5))) :
    Fold R B (l++r) ≃ₗ[R] (Fold R B l × Fold R B r) := by
  induction l with
  | nil => exact (LinearEquiv.uniqueProd (R:=R) (M:=Fold R B r) (M₂:=PUnit)).symm
  | cons j l h =>
    exact ((LinearEquiv.refl R (Atom R B j)).prodCongr h).trans
      (LinearEquiv.prodAssoc R (Atom R B j) (Fold R B l) (Fold R B r)).symm

private def finProd (n : ℕ) : (Fin (n+1) → R) ≃ₗ[R] (R × (Fin n → R)) :=
  (LinearEquiv.piCongrLeft' R (fun _ : Fin (n+1) => R) (finSuccEquiv n)).trans
    (LinearEquiv.piOptionEquivProd R)

private def allFree (n : ℕ) : Fold R B (List.replicate n none) ≃ₗ[R] (Fin n → R) := by
  induction n with
  | zero =>
    letI : Subsingleton (Fold R B []) := inferInstanceAs (Subsingleton PUnit)
    letI : Subsingleton (Fin 0 → R) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
    exact LinearEquiv.ofSubsingleton (R:=R) (Fold R B []) (Fin 0 → R)
  | succ n h =>
    rw [List.replicate_succ]
    exact ((LinearEquiv.refl R R).prodCongr h).trans (finProd (R:=R) n).symm

/-- Expand a `Form` into an ordinary finite sum of six atoms. Free summands
are replaced by actual copies of the distinguished trivial atom. -/
theorem normalize {N : Type u} [AddCommGroup N] [Module R N] {l : List (Fin 5)}
    (h : Form R B N l) :
    ∃ w, w.filterMap id = l ∧ Nonempty (Fold R B w ≃ₗ[R] N) := by
  induction h with
  | free N =>
    let I := Module.Free.ChooseBasisIndex R N
    let e := Fintype.equivFin I
    let b := (Module.Free.chooseBasis R N).equivFun
    have eq : N ≃ₗ[R] Fin (Fintype.card I) → R :=
      b.trans (LinearEquiv.piCongrLeft' R (fun _ : I => R) e)
    refine ⟨List.replicate (Fintype.card I) none,?_,⟨(allFree (R:=R) B _).trans eq.symm⟩⟩
    have drop (n : ℕ) : (List.replicate n (none : Option (Fin 5))).filterMap id = [] := by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ,List.filterMap_cons_none rfl,ih]
    exact drop _
  | term i =>
    exact ⟨[some i],rfl,⟨LinearEquiv.prodUnique (R:=R) (M:=B i) (M₂:=PUnit)⟩⟩
  | prod _ _ a b =>
    obtain ⟨x,hx,⟨ex⟩⟩ := a
    obtain ⟨y,hy,⟨ey⟩⟩ := b
    refine ⟨x++y,by rw [List.filterMap_append,hx,hy],
      ⟨(foldAppend (R:=R) B x y).trans (ex.prodCongr ey)⟩⟩
  | via e _ a =>
    obtain ⟨w,hw,⟨g⟩⟩ := a
    exact ⟨w,hw,⟨g.trans e⟩⟩

/-- The representation-side word check implies ordinary `Form.Unique`;
no cancellation of stable isomorphisms is used. -/
theorem unique_of_words
    (words : ∀ l r, (Fold R B l ≃ₗ[R] Fold R B r) → l.Perm r) :
    Unique R B := by
  intro N _ _ l r h k
  obtain ⟨x,rfl,⟨e⟩⟩ := normalize B h
  obtain ⟨y,rfl,⟨f⟩⟩ := normalize B k
  exact (words x y (e.trans f.symm)).filterMap id

variable [Nontrivial R]

private theorem indecomp_atom {N : Type u} [AddCommGroup N] [Module R N]
    (nonzero : ∀ j, Nontrivial (B j)) (iN : Indecomp R N) (no : ¬Module.Free R N)
    {l : List (Option (Fin 5))} (e : N ≃ₗ[R] Fold R B l) :
    ∃ j, Nonempty (N ≃ₗ[R] B j) := by
  cases l with
  | nil =>
    letI : Nontrivial N := iN.1
    letI : Subsingleton (Fold R B []) := inferInstanceAs (Subsingleton PUnit)
    obtain ⟨x,y,ne⟩ := exists_pair_ne N
    exact (ne (e.injective (Subsingleton.elim (e x) (e y)))).elim
  | cons j l =>
    haveI : Nontrivial (Atom R B j) := by
      cases j with
      | none => exact inferInstanceAs (Nontrivial R)
      | some i => exact nonzero i
    rcases iN.2 (Atom R B j) (Fold R B l) e with hx | hy
    · obtain ⟨a,b,ne⟩ := exists_pair_ne (Atom R B j)
      exact (ne (hx.elim a b)).elim
    · letI : _root_.Unique (Fold R B l) := { default := 0, uniq := fun x => hy.elim x 0 }
      have k : N ≃ₗ[R] Atom R B j := e.trans
        (LinearEquiv.prodUnique (R:=R) (M:=Atom R B j) (M₂:=Fold R B l))
      cases j with
      | none =>
        have k₀ : N ≃ₗ[R] R := k
        exact (no (Module.Free.of_equiv k₀.symm)).elim
      | some i => exact ⟨i,⟨k⟩⟩

variable {A : Fin 5 → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]

/-- Five pairwise different native modules fit injectively, hence
bijectively, into the five nontrivial representation slots. -/
theorem native_slots
    (nonzero : ∀ j, Nontrivial (B j))
    (native : ∀ i, Indecomp R (A i) ∧ ¬Module.Free R (A i))
    (distinct : ∀ i j, i ≠ j → IsEmpty (A i ≃ₗ[R] A j))
    (fit : ∀ i, ∃ l, Nonempty (Fold R B l ≃ₗ[R] A i)) :
    ∃ e : Equiv.Perm (Fin 5), ∀ i, Nonempty (A i ≃ₗ[R] B (e i)) := by
  have hit (i) : ∃ j, Nonempty (A i ≃ₗ[R] B j) := by
    obtain ⟨_,⟨f⟩⟩ := fit i
    exact indecomp_atom B nonzero (native i).1 (native i).2 f.symm
  choose τ ht using hit
  have inj : Function.Injective τ := by
    intro i j h
    by_contra ne
    obtain ⟨e⟩ := ht i
    obtain ⟨f⟩ := ht j
    have f' : A j ≃ₗ[R] B (τ i) := h.symm ▸ f
    exact (distinct i j ne).false (e.trans f'.symm)
  let e := Equiv.ofBijective τ ((Fintype.bijective_iff_injective_and_card τ).mpr ⟨inj,rfl⟩)
  exact ⟨e,ht⟩

omit [Nontrivial R] in
private theorem label_fold (e : Equiv.Perm (Fin 5))
    (read : ∀ i, Nonempty (A i ≃ₗ[R] B (e i))) (w : List (Option (Fin 5))) :
    Form R A (Fold R B w) ((w.filterMap id).map e.symm) := by
  induction w with
  | nil =>
    letI : Subsingleton (Fold R B []) := inferInstanceAs (Subsingleton PUnit)
    letI : Module.Free R (Fold R B []) := Module.Free.of_subsingleton _ _
    letI : Module.Finite R (Fold R B []) := Module.Finite.of_surjective
      (0 : R →ₗ[R] Fold R B []) (fun x => ⟨0,Subsingleton.elim _ x⟩)
    exact Form.free _
  | cons j w h =>
    cases j with
    | none => exact Form.prod (Form.free R) h
    | some j =>
      obtain ⟨f⟩ := read (e.symm j)
      have g : A (e.symm j) ≃ₗ[R] B j := Eq.mp (congrArg (fun k : Fin 5 => A (e.symm j) ≃ₗ[R] B k) (e.apply_symm_apply j)) f
      exact Form.prod (Form.via g (Form.term (e.symm j))) h

omit [Nontrivial R] in
private theorem label_form (e : Equiv.Perm (Fin 5))
    (read : ∀ i, Nonempty (A i ≃ₗ[R] B (e i)))
    {N : Type u} [AddCommGroup N] [Module R N] {l : List (Fin 5)}
    (h : Form R A N l) : Form R B N (l.map e) := by
  induction h with
  | free N => exact Form.free N
  | term i =>
    obtain ⟨f⟩ := read i
    exact Form.via f.symm (Form.term (e i))
  | prod _ _ h k => simpa only [List.map_append] using Form.prod h k
  | via f _ h => exact Form.via f h

variable [IsLocalRing R]

/-- Ordinary classification by the already fixed native family, using only
ordinary decompositions/multiplicity of the *representation* atoms. The atom
here indexed by `none` is literally the coefficient ring. -/
theorem classification_of_covariants
    (nonzero : ∀ j, Nontrivial (B j))
    (nf : ∀ i, Module.Finite R (A i) ∧ Depth.AtLeast R (A i) 2 ∧ ¬Module.Free R (A i))
    (ind : ∀ i, Indecomp R (A i))
    (distinct : ∀ i j, i ≠ j → IsEmpty (A i ≃ₗ[R] A j))
    (cover : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N],
      Depth.AtLeast R N 2 → ∃ w, Nonempty (Fold R B w ≃ₗ[R] N))
    (words : ∀ l r, (Fold R B l ≃ₗ[R] Fold R B r) → l.Perm r) :
    Classification R A := by
  letI : ∀ i, Module.Finite R (A i) := fun i => (nf i).1
  obtain ⟨e,read⟩ := native_slots B nonzero (fun i => ⟨ind i,(nf i).2.2⟩)
    distinct (fun i => cover (A i) (nf i).2.1)
  refine ⟨fun i => (nf i).1,fun i => (nf i).2.1,?_ ,?_⟩
  · intro N _ _ _ d
    obtain ⟨w,⟨f⟩⟩ := cover N d
    exact ⟨_,Form.via f (label_fold B e read w)⟩
  · intro N _ _ l r h k
    have t := unique_of_words B words N (l.map e) (r.map e)
      (label_form B e read h) (label_form B e read k)
    have key : e.symm ∘ e = (id : Fin 5 → Fin 5) := funext e.symm_apply_apply
    simpa only [List.map_map,key,List.map_id] using t.map e.symm

#print axioms normalize
#print axioms unique_of_words
#print axioms native_slots
#print axioms classification_of_covariants
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.Census
end
