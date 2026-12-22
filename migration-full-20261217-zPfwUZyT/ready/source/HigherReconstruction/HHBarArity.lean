import HigherReconstruction.HHArityUnary
import HigherReconstruction.HHBarSquare

/-!
# Eq. (4.2): finite cone for the actual two-ended bar map

The only remaining comparison in this file is on single-arity layers.
HHArityUnary and HHWordArity compute the two maps on each such layer in
terms of unary insertions and tensor powers on normalized cochains.
-/
namespace HigherReconstruction.HHArityCone
open BarTriangular BarCoderivation BarMarked BarVariation HHBarMap Spine.Coefficients
noncomputable section
variable {k A B R V : Type*} [Field k] [Ring R] [Algebra k R] [AddCommGroup V] [Module k V]

def bar (M : Model k A R) (D : Actions k R V) : System where
  V p := ↥(cochains k V M.g M.u p)
  d p := (d M D p).toAddMonoidHom
  sq p φ := d_sq M D p φ

def barArity (M : Model k A R) (D : Actions k R V) : (bar M D).Arity where
  atDeg p := Word.axis k V M.g M.u M.nonpos p
  filtered p n x hx := by
    apply (Word.axis_fil M.nonpos _).mpr
    exact ((Word.axis_fil M.nonpos _).mp hx).delta M D

theorem barArity_d (M : Model k A R) (D : Actions k R V) (p : ℤ) (n : ℕ)
    (φ : Word.layer k V M.g M.u p n) :
    (show Word.layer k V M.g M.u (p+1) n from
      ((barArity M D).gr n).d p φ).val.val = φ.val.val.comp (Word.unaryD M.g (unary M.m)) :=
  Word.project_d M D φ

/-- No cohomology comparison or multiplicativity of the unary coefficient is
imposed here. The last equality is the A-infinity morphism identity. -/
structure Transition (M : Model k A R) (N : Model k B R) where
  f : List A → Letters k B
  grade : Graded M.g N.g f
  strict : Strict M.u N.u f
  id0 : M.UnaryOnH0 N f
  amap : N.b.comp (expand f) = (expand f).comp M.b

namespace Transition
variable {M : Model k A R} {N : Model k B R} (t : Transition M N) (D : Actions k R V)

def pullback : (bar N D).Hom (bar M D) where
  app p := (pull (V:=V) t.grade t.strict p).toAddMonoidHom
  comm p x := (d_pull M D N t.grade t.strict t.id0 t.amap p x).symm

theorem preserves : (barArity N D).Preserves (barArity M D) (t.pullback D) := by
  intro p n φ hφ
  apply (Word.axis_fil M.nonpos _).mpr
  exact ((Word.axis_fil N.nonpos _).mp hφ).pre_expand t.f

abbrev grPull (n : ℕ) := (t.preserves D).grMap n

theorem grPull_apply (p : ℤ) (n : ℕ) (φ : Word.layer k V N.g N.u p n) :
    (show Word.layer k V M.g M.u p n from
      (t.grPull D n).app p φ).val.val = φ.val.val.comp (diagonal (unary t.f)).toLinearMap :=
  Word.project_pull t.grade t.strict φ

theorem cone_bound (p : ℤ) :
    ((t.preserves D).coneArity.atDeg p).bound = (p+1).toNat := by
  change max p.toNat (p+1).toNat = _
  omega

/-- The primitive is in the true cone one degree lower. We return the two
support bounds and the lower-arity vanishing conditions explicitly. -/
theorem cone_primitive (p : ℤ) (s : ℕ)
    (y : cochains k V M.g M.u (p+1)) (x : cochains k V N.g N.u ((p+1)+1))
    (hy : Fil s y.val) (hx : Fil s x.val)
    (cy : d M D (p+1) y + pull t.grade t.strict ((p+1)+1) x = 0)
    (cx : d N D ((p+1)+1) x = 0)
    (gr : ∀ n, s ≤ n → n ≤ ((p+1)+1).toNat →
      Function.Surjective ((t.grPull D n).onH p) ∧
      Function.Injective ((t.grPull D n).onH (p+1))) :
    ∃ (v : cochains k V M.g M.u p) (u : cochains k V N.g N.u (p+1)),
      Fil s v.val ∧ Fil s u.val ∧
      (∀ w : List A, p < w.length → v.val (word w) = 0) ∧
      (∀ w : List B, p+1 < w.length → u.val (word w) = 0) ∧
      d M D p v + pull t.grade t.strict (p+1) u = y ∧ -d N D (p+1) u = x := by
  let P := (t.preserves D).coneArity
  have hc : (t.pullback D).cone.d (p+1) (y, x) = 0 :=
    Prod.ext cy (show -d N D ((p+1)+1) x = 0 by rw [cx, neg_zero])
  have hs : (P.atDeg (p+1)).Fil s (y,x) :=
    (Axis.pair_fil _ _ _).mpr ⟨(Word.axis_fil M.nonpos _).mpr hy, (Word.axis_fil N.nonpos _).mpr hx⟩
  have ex : ∀ n, s ≤ n → n ≤ (P.atDeg (p+1)).bound → ((P.gr n).slice p).Exact := by
    intro n ns nb z hz
    obtain ⟨sur, inj⟩ := gr n ns (nb.trans_eq (t.cone_bound D (p+1)))
    have hdz : (t.grPull D n).cone.d (p+1) z = 0 :=
      ((t.preserves D).gr_cone_d n (p+1) z).symm.trans hz
    obtain ⟨a, ha⟩ := (t.grPull D n).cone_exact p sur inj z hdz
    exact ⟨a, ((t.preserves D).gr_cone_d n p a).trans ha⟩
  obtain ⟨⟨v,u⟩, hf, he⟩ := P.filtered_primitive p s _ hc hs ex
  obtain ⟨hv, hu⟩ := (Axis.pair_fil _ _ _).mp hf
  exact ⟨v,u, (Word.axis_fil M.nonpos _).mp hv, (Word.axis_fil N.nonpos _).mp hu,
    finite_arity M.nonpos (show (show cochains k V M.g M.u p from v).val ∈ cochains k V M.g M.u p from v.property),
    finite_arity N.nonpos (show (show cochains k V N.g N.u (p+1) from u).val ∈ cochains k V N.g N.u (p+1) from u.property),
    congrArg Prod.fst he, congrArg Prod.snd he⟩

/-- Sufficient condition at the actual unary tensor maps, for use by the
subsequent explicit contracting homotopy. -/
theorem bijective_of_layers (p : ℤ)
    (layers : ∀ n q, Function.Bijective ((t.grPull D n).onH q)) :
    Function.Bijective ((t.pullback D).onH p) :=
  (t.preserves D).bijective p (fun q _ n _ => ⟨(layers n q).2, (layers n (q+1)).1⟩)

end Transition
end
end HigherReconstruction.HHArityCone
