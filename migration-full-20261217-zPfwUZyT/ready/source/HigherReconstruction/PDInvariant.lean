import HigherReconstruction.PDTop

/-!
# §6.2. From word-by-word completed quasi-isomorphisms to h-invariance

All filtration maps are between actual quotients of cycles. Filtration
degree q is compared using the internal differential alone; arbitrary
lower components need not split off as chain summands.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

namespace Pieces
variable {P Q : Pieces k}

namespace Map
variable {f : Map P Q} {a : Faces P} {b : Faces Q}
variable (h : f.Natural a b) (i : ℕ)

theorem gr_inj (h : f.Natural a b) (i : ℕ) (hi : (f.word i).Good) (n : ℤ) :
    Function.Injective ((gr h i).onH n) := by
  have kernel : ∀ t, (gr h i).onH n t = 0 → t = 0 := by
    intro t
    induction t using Submodule.Quotient.induction_on with
    | _ z =>
      intro hz
      rw [Compatible.onH_mk, a.boundary_iff] at hz
      obtain ⟨v,hv,he⟩ := hz
      rw [gr_word] at he
      obtain ⟨u,_,hu,_,hu',_⟩ :=
        QuasiIso.cone hi (n-1) (z.val i) v
          (by rw [sub_add_cancel]; exact z.property.1 i) hv (b.closed z) he.symm
      exact (b.boundary_iff _ _ z).mpr ⟨u,hu,hu'⟩
  intro x y he
  exact sub_eq_zero.mp (kernel (x-y) (by rw [map_sub,he,sub_self]))

theorem gr_surj (h : f.Natural a b) (i : ℕ) (hi : (f.word i).Good) (n : ℤ) :
    Function.Surjective ((gr h i).onH n) := by
  intro t
  induction t using Submodule.Quotient.induction_on with
  | _ z =>
    obtain ⟨u,v,hu,hv,hdu,hv'⟩ :=
      QuasiIso.cone hi n 0 (z.val i) ((Q.term i).C _).zero_mem (z.property.1 i)
        (map_zero _) ((a.closed z).trans (map_zero _).symm)
    let w := b.liftCycle (q:=i) (n:=n) u hu hdu.symm
    refine ⟨Submodule.Quotient.mk w, ?_⟩
    rw [Compatible.onH_mk]
    symm
    apply sub_eq_zero.mp
    rw [← Submodule.Quotient.mk_sub,a.boundary_iff]
    refine ⟨v,hv,?_⟩
    change z.val i - ((gr h i).cycles n w).val i = _
    have hw : w.val i = u := by
      change (Pi.single i u : Q.Total) i = u
      rw [Pi.single_eq_same]
    rw [gr_word,hw,hv',add_sub_cancel_left]

theorem graded_iso (h : f.Natural a b) (hf : f.Good) : (filtered h).GradedIso :=
  fun i n => ⟨gr_inj h i (hf.word i) n,gr_surj h i (hf.word i) n⟩

theorem total_quasi (h : f.Natural a b) (hf : f.Good) : QuasiIso (chain h) :=
  (filtered h).compare (graded_iso h hf)

end Map
end Pieces

variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

/-- The lower maps are defined on actual word tensors and satisfy their
mixed differential laws. No graded quasi-isomorphism, contraction,
splitting, convergence, or uniform bound is an input. -/
theorem h_invariance (P : Corners A) (Q : Corners B) (F : Arrow A B)
    (comm : P.Commutes Q F) (hq : QuasiIso F.pc)
    (a : Pieces.Faces P.pieces) (b : Pieces.Faces Q.pieces)
    (hn : (P.map Q F).Natural a b) : QuasiIso (Pieces.Map.chain hn) :=
  Pieces.Map.total_quasi hn (P.map_good Q F comm hq)

#print axioms h_invariance
end HigherReconstruction.PCDual

