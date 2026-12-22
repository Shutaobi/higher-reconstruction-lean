import HigherReconstruction.HHBarArity
import HigherReconstruction.HHNormalizedTensor
import HigherReconstruction.HHBarQuotient

/-!
# Eq. (4.2) from a strictly unital minimal-model quasi-isomorphism

No injectivity, surjectivity, acyclicity, or convergence hypothesis is made on
*any* tensor layer, normalized Hochschild complex, mapping cone or its cohomology.
Only the original unary map is assumed a quasi-isomorphism. The proof works on
actual normalized word cochains, in arbitrary dimension and in all arities.

The external Q-bar-resolution theorem is used only in toExt and simple, as
the last identification on the Q side. Arguments p to H and onH refer to
the start of the slice p,p+1,p+2, i.e. the degree of interest is p+1.
-/
namespace HigherReconstruction.HHArityCone
open BarTriangular BarCoderivation BarVariation BarMarked HHBarMap Spine.Coefficients
noncomputable section
variable {k A B R V : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]

theorem unary_grade (M : Model k A R) : Word.Degree M.g M.g 1 M.d₁ := by
  intro x y hy
  rw [Model.d₁, unary_single] at hy
  simpa only [degree, List.map_singleton, List.sum_singleton] using M.grade [x] (by simp) y hy

theorem gr_minimal (M : Model k A R) (D : Actions k R V) (minimal : M.d₁ = 0)
    (n : ℕ) (p : ℤ) (φ : Word.layer k V M.g M.u p n) :
    ((barArity M D).gr n).d p φ = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  have hp := barArity_d M D p n φ
  rw [show unary M.m = 0 from minimal, Word.unaryD_zero, LinearMap.comp_zero] at hp
  exact hp

namespace Transition
variable {M : Model k A R} {N : Model k B R} (t : Transition M N) (D : Actions k R V)

theorem iGrade : Word.Degree M.g N.g 0 (unary t.f) := by
  intro x y hy
  rw [unary_single] at hy
  simpa only [degree, List.map_singleton, List.sum_singleton, add_zero] using
    t.grade [x] (by simp) y hy

theorem iUnit : unary t.f (Finsupp.single M.u 1) = Finsupp.single N.u 1 := by
  rw [unary_single, t.strict.unit]

theorem iCycle (minimal : M.d₁ = 0) (x : Letters k A) :
    N.d₁ (unary t.f x) = 0 := by
  have h := M.d₁_unary N t.amap
  rw [minimal, LinearMap.comp_zero] at h
  exact LinearMap.congr_fun h x

theorem split (minimal : M.d₁ = 0) (qi : Word.Quasi (unary t.f) N.d₁) :
    Nonempty (Word.GradedRetract M.g N.g (unary t.f) N.d₁) :=
  qi.graded_split (t.iCycle minimal) (fun x => LinearMap.congr_fun N.d₁_sq x)
    t.iGrade (unary_grade N)

theorem gr_surjective (T : Word.GradedRetract M.g N.g (unary t.f) N.d₁)
    (n : ℕ) (p : ℤ) : Function.Surjective ((t.grPull D n).onH p) := by
  apply ((t.grPull D n).surjective_iff p).mpr
  intro y _
  let φ : Word.layer k V M.g M.u (p+1) n := y
  let x := T.back t.iUnit φ
  refine ⟨x, 0, ?_, ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    have e := barArity_d N D (p+1) n x
    refine e.trans ?_
    change (φ.val.val.comp (diagonal T.r).toLinearMap).comp (Word.unaryD N.g N.d₁) = 0
    rw [LinearMap.comp_assoc, Word.diag_kills_unary N.g T.rb, LinearMap.comp_zero]
  · rw [map_zero, zero_add]
    apply Subtype.ext
    apply Subtype.ext
    refine (t.grPull_apply D _ _ x).trans ?_
    apply LinearMap.ext
    intro w
    change φ.val.val (((diagonal T.r).comp (diagonal (unary t.f))) w) = φ.val.val w
    rw [diagonal_comp, show T.r.comp (unary t.f) = LinearMap.id from LinearMap.ext T.ri,
      diagonal_id, AlgHom.id_apply]

theorem gr_injective (minimal : M.d₁ = 0)
    (T : Word.GradedRetract M.g N.g (unary t.f) N.d₁)
    (n : ℕ) (p : ℤ) : Function.Injective ((t.grPull D n).onH p) := by
  apply ((t.grPull D n).injective_iff p).mpr
  intro x hx w hw
  let φ : Word.layer k V N.g N.u (p+1) n := x
  have hd : φ.val.val.comp (Word.unaryD N.g N.d₁) = 0 :=
    (barArity_d N D (p+1) n φ).symm.trans
      (congrArg (fun a : Word.layer k V N.g N.u ((p+1)+1) n => a.val.val) hx)
  have hi : φ.val.val.comp (diagonal (unary t.f)).toLinearMap = 0 :=
    (t.grPull_apply D (p+1) n φ).symm.trans
      (congrArg (fun a : Word.layer k V M.g M.u (p+1) n => a.val.val)
        (hw.symm.trans (gr_minimal M D minimal n p w)))
  refine ⟨T.hom t.iUnit t.iGrade φ, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  refine (barArity_d N D p n _).trans ?_
  apply LinearMap.ext
  intro z
  change φ.val.val (T.H (Word.unaryD N.g N.d₁ z)) = φ.val.val z
  have h := congrArg φ.val.val (T.homotopy t.iGrade (unary_grade N) (t.iCycle minimal) z)
  have e1 : φ.val.val (Word.unaryD N.g N.d₁ (T.H z)) = 0 :=
    LinearMap.congr_fun hd (T.H z)
  have e2 : φ.val.val (diagonal T.j z) = 0 := by
    rw [Word.GradedRetract.j, ← diagonal_comp]
    exact LinearMap.congr_fun hi (diagonal T.r z)
  rw [map_add, map_sub, e1, e2, zero_add, sub_zero] at h
  exact h

theorem gr_bijective (minimal : M.d₁ = 0) (qi : Word.Quasi (unary t.f) N.d₁)
    (n : ℕ) (p : ℤ) : Function.Bijective ((t.grPull D n).onH p) := by
  obtain ⟨T⟩ := t.split minimal qi
  exact ⟨t.gr_injective D minimal T n p, t.gr_surjective D T n p⟩

/-- The actual pullback on the quotient of cycles by boundaries is bijective. -/
theorem bijective (minimal : M.d₁ = 0) (qi : Word.Quasi (unary t.f) N.d₁) (p : ℤ) :
    Function.Bijective ((t.pullback D).onH p) :=
  t.bijective_of_layers D p (t.gr_bijective D minimal qi)

def comparison (minimal : M.d₁ = 0) (qi : Word.Quasi (unary t.f) N.d₁) (p : ℤ) :
    (bar N D).H p ≃+ (bar M D).H p :=
  AddEquiv.ofBijective ((t.pullback D).onH p) (t.bijective D minimal qi p)

def toExt (minimal : M.d₁ = 0) (qi : Word.Quasi (unary t.f) N.d₁) (p : ℤ)
    {E : Type*} (barResolution : (bar N D).H p ≃ E) : (bar M D).H p ≃ E :=
  (t.comparison D minimal qi p).symm.toEquiv.trans barResolution

theorem simple (minimal : M.d₁ = 0) (qi : Word.Quasi (unary t.f) N.d₁) (p : ℤ)
    {I : Type*} {Ext : I → Type*} (i : I) (barResolution : (bar N D).H p ≃ Ext i) :
    FiniteFactors Ext ((bar M D).slice p) :=
  .simple i (t.toExt D minimal qi p barResolution)

end Transition
end
end HigherReconstruction.HHArityCone
