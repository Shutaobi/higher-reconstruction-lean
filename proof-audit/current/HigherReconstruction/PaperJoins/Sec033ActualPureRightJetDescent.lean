import HigherReconstruction.PeifferJetAssemble

/-! Remark 3.3: pure right-equivalence descent, not contact descent.
The same original commutative finite jets, polynomial coordinates,
Chevalley and Nullstellensatz remain. Add the one literal equation
that the weighted contact transformation fixes 1. The projected
stabilizer is the intersection with this closed subgroup. Its
effective limit is assembled directly as an algebra automorphism,
so no multiplicative unit is introduced. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200

namespace Frame
variable {ι : Type} [Fintype ι] (b : Module.Basis ι k A)
open MvPolynomial Moser.AffineZariski Moser.InverseLimit Set

def rightSystem33 (x y : A) : Set (MvPolynomial (Coord ι) k) :=
  system b x y ∪ system b 1 1

theorem right_closed33 (x y : A) :
    code b '' {g : group k A | g.val x=y ∧ g.val 1=1} =
      zeroSet (rightSystem33 b x y) := by
  ext a
  constructor
  · rintro ⟨g,hg,rfl⟩
    have hx : code b g ∈ zeroSet (system b x y) := by
      rw [←closed b x y]
      exact ⟨g,hg.1,rfl⟩
    have h1 : code b g ∈ zeroSet (system b 1 1) := by
      rw [←closed b 1 1]
      exact ⟨g,hg.2,rfl⟩
    intro p hp
    exact hp.elim (hx p) (h1 p)
  · intro ha
    have hx : a ∈ zeroSet (system b x y) := fun p hp => ha p (Or.inl hp)
    have h1 : a ∈ zeroSet (system b 1 1) := fun p hp => ha p (Or.inr hp)
    rw [←closed b x y] at hx
    rw [←closed b 1 1] at h1
    obtain ⟨g,hg,eg⟩ := hx
    obtain ⟨g',hg',eg'⟩ := h1
    have e : g=g' := code_injective b (eg.trans eg'.symm)
    subst g'
    exact ⟨g,⟨hg,hg'⟩,eg⟩

section Rational
variable {K : Type w} [Field K] [Algebra k K]
    {B : Type z} [CommRing B] [Algebra K B]
    (c : Module.Basis ι K B) (j : A →+* B)
    (hr : ∀ (x : A) (i : ι), c.repr (j x) i = algebraMap k K (b.repr x i))
    (hb : ∀ i, j (b i) = c i)

include hr hb in
theorem rational_right33 (nul : AffineNullstellensatz k) (x y : A)
    (h : ∃ g : group K B, g.val (j x)=j y ∧ g.val 1=1) :
    ∃ g : group k A, g.val x=y ∧ g.val 1=1 := by
  obtain ⟨g,hx,h1⟩ := h
  have s := (system_eval b c (algebraMap k K) j hr hb (code c g) x y).mpr
    ((valid_iff _ _ _ _).mpr ⟨g,hx,rfl⟩)
  have hunit : g.val (j (1:A))=j (1:A) := by simpa using h1
  have s1 := (system_eval b c (algebraMap k K) j hr hb (code c g) 1 1).mpr
    ((valid_iff _ _ _ _).mpr ⟨g,hunit,rfl⟩)
  have a : ∀ p ∈ rightSystem33 b x y, MvPolynomial.aeval (R:=k) (code c g) p = 0 := by
    intro p hp
    rw [aeval_eq_eval₂Hom]
    exact hp.elim (s p) (s1 p)
  by_contra no
  have imp : ∀ z ∈ zeroSet (rightSystem33 b x y), MvPolynomial.eval z (1 : MvPolynomial (Coord ι) k)=0 := by
    rw [←right_closed33 b x y]
    rintro _ ⟨g,hg,rfl⟩
    exact (no ⟨g,hg⟩).elim
  have bad := domain_vanish (nul _) _ _ a _ imp
  rw [map_one] at bad
  exact one_ne_zero bad
end Rational

section Piece
variable {B : Type w} [CommRing B] [Algebra k B] {η : Type} [Fintype η]
    (c : Module.Basis η k B)

include b in
theorem projected_right_piece33 (ch : ChevalleyOpen k) (x : A)
    (π : A →ₐ[k] B) (s : Function.Surjective π)
    (f : group k A →* group k B) (h : ∀ g y, (f g).val (π y)=π (g.val y)) :
    let H : Set (group k B) := (((stabilizer k x ⊓ stabilizer k (1:A)).map f) : Set (group k B))
    ∃ U : Set (group k B), @IsOpen _ (topology c) U ∧
      (U ∩ @closure _ (topology c) H).Nonempty ∧ U ∩ @closure _ (topology c) H ⊆ H := by
  let H := (stabilizer k x ⊓ stabilizer k (1:A)).map f
  choose q hq using quotient_entry b c π s f h
  let e : (Coord ι → k) → Coord η → k := fun z i => MvPolynomial.eval z (q i)
  have eval_eq : (fun g => e (code b g)) = (fun g => code c (f g)) :=
    funext (fun a => funext (fun i => hq i a))
  have eq : e '' zeroSet (rightSystem33 b x x) = code c '' (H : Set (group k B)) := by
    rw [←right_closed33 b x x,Set.image_image,eval_eq]
    change (fun g => code c (f g)) '' ((stabilizer k x ⊓ stabilizer k (1:A)) : Set (group k A)) =
      code c '' (f '' ((stabilizer k x ⊓ stabilizer k (1:A)) : Set (group k A)))
    rw [Set.image_image]
  have ne : (e '' zeroSet (rightSystem33 b x x)).Nonempty :=
    eq.symm ▸ ⟨_,1,H.one_mem,rfl⟩
  obtain ⟨U,hU,hne,hsub⟩ := ch _ _ (rightSystem33 b x x) q ne
  letI : TopologicalSpace (Coord η → k) := affineTopology _ k
  letI : TopologicalSpace (group k B) := topology c
  have d : Topology.IsInducing (code c) := ⟨rfl⟩
  change (U ∩ closure (e '' zeroSet (rightSystem33 b x x))).Nonempty at hne
  change U ∩ closure (e '' zeroSet (rightSystem33 b x x)) ⊆ e '' zeroSet (rightSystem33 b x x) at hsub
  rw [eq] at hne hsub
  refine ⟨code c ⁻¹' U,hU.preimage d.continuous,?_,?_⟩
  · obtain ⟨y,hy⟩ := hne
    obtain ⟨g,hg,rfl⟩ := hsub hy
    exact ⟨g,hy.1,subset_closure hg⟩
  · intro g hg
    have hgc : code c g ∈ closure (code c '' (H : Set (group k B))) := by
      have hgc := hg.2
      exact (show g ∈ code c ⁻¹' closure (code c '' (H : Set (group k B))) by
        rw [←d.closure_eq_preimage_closure_image]; exact hgc)
    obtain ⟨a,ha,ea⟩ := hsub ⟨hg.1,hgc⟩
    exact (code_injective c ea) ▸ ha
end Piece
end Frame

open ContactFormal.Adic
variable (k)
def RightTransport33 (I : Ideal A) (F G : A) (n : ℕ) : Set (group k (Quot I n)) :=
  {g | g.val (cut (k:=k) I n F)=cut (k:=k) I n G ∧ g.val 1=1}

variable {k}
variable (I : Ideal A) [I.IsPrime] (F G : A) {m n : ℕ}

def lowerRight33 (n m : ℕ) (h : m≤n) (p : RightTransport33 k I F G n) :
    RightTransport33 k I F G m := by
  refine ⟨restrict I h p.val,?_⟩
  constructor
  · change (restrict I h p.val).val (cut (k:=k) I m F)=cut (k:=k) I m G
    rw [←drop_cut (k:=k) I h F,restrict_apply,p.property.1,drop_cut]
  · have e := restrict_apply (k:=k) I h p.val (1:Quot I n)
    simpa only [map_one,p.property.2] using e

theorem lowerRight_comp33 (r n m : ℕ) (t : n≤r) (h : m≤n)
    (p : RightTransport33 k I F G r) :
    lowerRight33 I F G n m h (lowerRight33 I F G r n t p) =
      lowerRight33 I F G r m (h.trans t) p :=
  Subtype.ext (restrict_comp I h t p.val)

theorem lowerRight_range33 (h : m≤n) (a : RightTransport33 k I F G n) :
    Set.range (lowerRight33 (k:=k) I F G n m h) =
      Subtype.val ⁻¹' ((fun x => restrict I h a.val * x) ''
        (((stabilizer k (cut (k:=k) I n F) ⊓ stabilizer k (1:Quot I n)).map
          (restrict I h)) : Set (group k (Quot I m)))) := by
  ext b
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨_,⟨a.val⁻¹*c.val,?_,rfl⟩,?_⟩
    · constructor
      · change a.val.val.symm (c.val.val (cut (k:=k) I n F))=cut (k:=k) I n F
        rw [c.property.1]
        exact (congrArg a.val.val.symm (Eq.symm a.property.1)).trans (a.val.val.symm_apply_apply _)
      · change a.val.val.symm (c.val.val 1)=1
        rw [c.property.2]
        exact (congrArg a.val.val.symm (Eq.symm a.property.2)).trans (a.val.val.symm_apply_apply _)
    · change restrict I h a.val * restrict I h (a.val⁻¹*c.val)=restrict I h c.val
      rw [←map_mul,mul_inv_cancel_left]
  · rintro ⟨_,⟨t,ht,rfl⟩,e⟩
    refine ⟨⟨a.val*t,?_⟩,Subtype.ext ?_⟩
    · constructor
      · change a.val.val (t.val (cut (k:=k) I n F))=cut (k:=k) I n G
        have htx : t.val (cut (k:=k) I n F)=cut (k:=k) I n F := ht.1
        rw [htx,a.property.1]
      · change a.val.val (t.val 1)=1
        have ht1 : t.val 1=1 := ht.2
        rw [ht1,a.property.2]
    · exact (map_mul _ _ _).trans e

theorem right_from_levels33 [IsAdicComplete I A]
    (p : ∀ n,RightTransport33 k I F G n)
    (co : ∀ n,lowerRight33 I F G (n+1) n (Nat.le_succ n) (p (n+1))=p n) :
    ∃ σ : A ≃ₐ[k] A,σ F=G := by
  let q : ∀ n,Transport k I F G n := fun n=>⟨(p n).val,(p n).property.1⟩
  have co' : ∀ n, lower I F G (n+1) n (Nat.le_succ n) (q (n+1))=q n := by
    intro n
    apply Subtype.ext
    have e := congrArg (fun x : RightTransport33 k I F G n => x.val) (co n)
    change restrict I (Nat.le_succ n) (p (n+1)).val = (p n).val at e
    change restrict I (Nat.le_succ n) (q (n+1)).val = (q n).val
    exact e
  have h := all_levels I F G q co'
  let T : Tower (k:=k) I := {
    levels := fun n=>Element.normalize (q n).val
    natural := by
      intro m n e x
      rw [←h m n e]
      exact Element.descend_normalize _ (drop_surjective I e) (q n).val
        ⟨preserves_weight I e _,preserves_weight I e _⟩ x }
  refine ⟨T.assemble,cut_separates (k:=k) I ?_⟩
  intro n
  rw [T.assemble_spec]
  have e := Element.action (p n).val (cut (k:=k) I n F)
  rw [Element.weight_val,(p n).property.2,mul_one] at e
  exact e.trans (p n).property.1

namespace Disk
open ContactFormal ContactFormal.Series MvPowerSeries
open Moser.AffineZariski Moser.InverseLimit TopologicalSpace
variable {J : Type v} [Fintype J] [DecidableEq J]
attribute [local instance] prime

theorem right_simultaneous33 (ch : ChevalleyOpen k) (F G : MvPowerSeries J k)
    (points : ∀ n,Nonempty (RightTransport33 k (coordIdeal k J) F G n)) :
    ∃ p : ∀ n,RightTransport33 k (coordIdeal k J) F G n,∀ n,
      lowerRight33 (coordIdeal k J) F G (n+1) n (Nat.le_succ n) (p (n+1))=p n := by
  let I := coordIdeal k J
  letI : ∀ n,TopologicalSpace (group k (Layer k J n)) := fun n=>Frame.topology (basis k J n)
  letI : ∀ n,NoetherianSpace (group k (Layer k J n)) := fun n=>Frame.noetherian (basis k J n)
  refine JetImages.compatible_jets_of_coset_pieces
    (G:=fun n=>group k (Layer k J n)) (T:=fun n=>RightTransport33 k I F G n)
    (lowerRight33 I F G) (lowerRight_comp33 I F G) points
    (fun _=>Subtype.val) (fun _=>continuous_subtype_val)
    (fun n=>Frame.left (basis k J n)) (fun n=>Frame.right (basis k J n))
    (fun n=>Frame.inverse (basis k J n)) ?_
  intro m n h
  obtain ⟨p⟩ := points m
  obtain ⟨U,ho,hn,hs⟩ := Frame.projected_right_piece33 (basis k J m) (basis k J n) ch
    (ContactFormal.Adic.cut (k:=k) I m F) (drop (k:=k) I h) (drop_surjective I h)
    (restrict I h) (restrict_apply I h)
  exact ⟨_,_,U,ho,hn,hs,lowerRight_range33 I F G h p⟩

theorem right_of_jets33 (ch : ChevalleyOpen k) (F G : MvPowerSeries J k)
    (points : ∀ n,Nonempty (RightTransport33 k (coordIdeal k J) F G n)) :
    ∃ σ : MvPowerSeries J k ≃ₐ[k] MvPowerSeries J k,σ F=G := by
  letI : IsAdicComplete (coordIdeal k J) (MvPowerSeries J k) := coordinate_adic_complete
  obtain ⟨p,h⟩ := right_simultaneous33 ch F G points
  exact right_from_levels33 (coordIdeal k J) F G p h

theorem right_transport_at33 (F G : MvPowerSeries J k)
    (e : MvPowerSeries J k ≃ₐ[k] MvPowerSeries J k) (h : e F=G) (n : ℕ) :
    Nonempty (RightTransport33 k (coordIdeal k J) F G n) := by
  let g := combine e 1
  have eq : g.val F=G := by
    change (1:(MvPowerSeries J k)ˣ).val * e F=G
    simpa only [Units.val_one,one_mul] using h
  have gu : g.val 1=1 := by
    change (1:(MvPowerSeries J k)ˣ).val * e 1=1
    simp
  let d := Element.descend (ContactFormal.Adic.cut (k:=k) (coordIdeal k J) n)
    (cut_surjective _) g ⟨preserves_cut _,preserves_cut _⟩
  refine ⟨⟨d,?_⟩⟩
  constructor
  · exact (Element.descend_apply _ _ _ ⟨preserves_cut _,preserves_cut _⟩ F).trans
      (congrArg (ContactFormal.Adic.cut (k:=k) _ _) eq)
  · have e := Element.descend_apply (ContactFormal.Adic.cut (k:=k) (coordIdeal k J) n)
      (cut_surjective _) g ⟨preserves_cut _,preserves_cut _⟩ (1:MvPowerSeries J k)
    change d.val (ContactFormal.Adic.cut (k:=k) (coordIdeal k J) n 1)=ContactFormal.Adic.cut (k:=k) (coordIdeal k J) n (g.val 1) at e
    simpa only [gu,map_one] using e

variable {K : Type w} [Field K] [Algebra k K]

theorem right_move_point33 (nul : AffineNullstellensatz k) (F G : MvPowerSeries J k)
    {n : ℕ}
    (p : RightTransport33 K (coordIdeal K J) (MvPowerSeries.map (algebraMap k K) F)
      (MvPowerSeries.map (algebraMap k K) G) n) :
    Nonempty (RightTransport33 k (coordIdeal k J) F G n) := by
  obtain ⟨g,hg,h1⟩ := Frame.rational_right33 (basis k J n) (basis K J n)
    (extend (algebraMap k K) J n) (extend_repr _) (extend_basis _) nul
    (ContactFormal.Adic.cut (k:=k) (coordIdeal k J) n F) (ContactFormal.Adic.cut (k:=k) (coordIdeal k J) n G)
    ⟨p.val,by rw [extend_cut,extend_cut]; exact p.property.1,p.property.2⟩
  exact ⟨⟨g,hg,h1⟩⟩

/-- The right-only descent needed if the relative comparison is made
over a common coefficient extension. No contact multiplier exists
in either the hypotheses or the conclusion. -/
theorem right_descent33 (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (F G : MvPowerSeries J k)
    (e : MvPowerSeries J K ≃ₐ[K] MvPowerSeries J K)
    (h : e (MvPowerSeries.map (algebraMap k K) F)=MvPowerSeries.map (algebraMap k K) G) :
    ∃ σ : MvPowerSeries J k ≃ₐ[k] MvPowerSeries J k,σ F=G := by
  apply right_of_jets33 ch F G
  intro n
  obtain ⟨p⟩ := right_transport_at33 _ _ e h n
  exact right_move_point33 nul F G p

#print axioms Frame.right_closed33
#print axioms Frame.rational_right33
#print axioms Frame.projected_right_piece33
#print axioms right_from_levels33
#print axioms right_simultaneous33
#print axioms right_descent33
end Disk
end HigherReconstruction.ContactDescent
end
