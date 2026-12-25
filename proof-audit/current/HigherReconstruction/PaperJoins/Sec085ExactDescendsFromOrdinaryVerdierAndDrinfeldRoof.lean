import HigherReconstruction.HHPeriodDGDescent

/-! Strictify the ordinary object-map of a represented Drinfeld quotient
quasi-functor without assuming equality of dg representatives.
Only the actual ordinary Verdier factorization and the published
quasi-functor factorization up to natural isomorphism are inputs.
The naturality on all H* arrows is internal: use the genuine roofs on
homogeneous classes, then the actual direct-sum grading. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
universe u v w
variable {k : Type u} [Field k] {O : Type v} {U : Type w}
variable {C V : Cat.{u} O} {D : Cat.{u} U}
variable [Enriched k C] [Enriched k V] [Enriched k D]
variable {q : Functor C V id} {P : O → Prop}
variable {f g : O → U} {F : Functor C D f}
variable {J : Functor V D g} {G : Functor V D f}
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

private theorem naturalQuotientHomogeneous85
    (r : RoofCalculus q P) (n : Natural (q.follow J) F)
    (h : Factors q F G) {X Y : O} {i : ℤ} {x : V.Hom X Y}
    (hx : x ∈ V.W X Y i) :
    D.mul (J.map x) (n.iso Y).hom = D.mul (n.iso X).hom (G.map x) := by
  obtain ⟨Z,s,b,hs,hb,he⟩ := r.represent hx
  obtain ⟨e,ee⟩ := r.invert hs
  have nb : D.mul (J.map (q.map b)) (n.iso Y).hom =
      D.mul (n.iso Z).hom (F.map b) := n.square b
  have ns : D.mul (J.map (q.map s)) (n.iso X).hom =
      D.mul (n.iso Z).hom (F.map s) := n.square s
  apply (J.iso e).cancel
  change D.mul (J.map e.hom) (D.mul (J.map x) (n.iso Y).hom) =
    D.mul (J.map e.hom) (D.mul (n.iso X).hom (G.map x))
  rw [ee]
  calc
    _ = D.mul (J.map (q.map b)) (n.iso Y).hom := by
      rw [← D.assoc,← J.mul,he]
      rfl
    _ = D.mul (n.iso Z).hom (F.map b) := nb
    _ = D.mul (n.iso Z).hom (G.map (q.map b)) :=
      congrArg (D.mul (n.iso Z).hom) (h b).symm
    _ = D.mul (n.iso Z).hom (D.mul (G.map (q.map s)) (G.map x)) := by
      rw [← G.mul,he]
      rfl
    _ = D.mul (n.iso Z).hom (D.mul (F.map s) (G.map x)) :=
      congrArg (fun z => D.mul (n.iso Z).hom (D.mul z (G.map x))) (h s)
    _ = D.mul (J.map (q.map s)) (D.mul (n.iso X).hom (G.map x)) := by
      rw [← D.assoc,← ns,D.assoc]

/-- Equality up to natural isomorphism on the original quotient map
extends to every actual graded quotient arrow. No arbitrary triangle
conjugation principle is needed: G is the genuine ordinary factor. -/
def naturalOnQuotientFromOrdinaryFactors85
    (r : RoofCalculus q P) (n : Natural (q.follow J) F)
    (h : Factors q F G)
    (grading : ∀ X Y : O, DirectSum.IsInternal (V.space k X Y)) :
    Natural J G where
  iso X := n.iso X
  square := by
    intro X Y x
    obtain ⟨z,rfl⟩ := (grading X Y).2 x
    refine DirectSum.induction_on z ?_ ?_ ?_
    · simp only [map_zero,D.zero_mul,D.mul_zero]
    · intro i a
      change D.mul (J.map ((DirectSum.coeLinearMap (V.space k X Y))
        (DirectSum.of (fun j : ℤ => ↥(V.space k X Y j)) i a))) (n.iso Y).hom =
        D.mul (n.iso X).hom (G.map ((DirectSum.coeLinearMap (V.space k X Y))
          (DirectSum.of (fun j : ℤ => ↥(V.space k X Y j)) i a)))
      rw [DirectSum.coeLinearMap_of]
      exact naturalQuotientHomogeneous85 r n h a.property
    · intro a b ha hb
      rw [map_add,map_add,map_add,D.add_mul,D.mul_add,ha,hb]

namespace DG
variable {A : DG k C} {W : DG k V} {L : DG k D}

/-- Change only the H* representative of a roof by a natural
isomorphism; its two actual strict dg arrows stay literally the same. -/
def Roof.retargetAlongNatural85 (r : Roof W L J) (n : Natural J G) :
    Roof W L G where
  M := r.M
  S := r.S
  middle := r.middle
  leftObj := r.leftObj
  rightObj := r.rightObj
  left := r.left
  right := r.right
  p := r.p
  t := r.t
  left_qi := r.left_qi
  agree :=
    { iso := fun X => ((n.symm).iso (r.leftObj X)).comp (r.agree.iso X) (by decide)
      square := by
        intro X Y a
        have hn := (n.symm).square (r.left.map a)
        have hr := r.agree.square a
        change D.mul (G.map (r.left.map a))
            (D.mul ((n.symm).iso (r.leftObj Y)).hom (r.agree.iso Y).hom) =
          D.mul (D.mul ((n.symm).iso (r.leftObj X)).hom (r.agree.iso X).hom)
            (r.right.map a)
        change D.mul (G.map (r.left.map a)) ((n.symm).iso (r.leftObj Y)).hom =
          D.mul ((n.symm).iso (r.leftObj X)).hom (J.map (r.left.map a)) at hn
        change D.mul (J.map (r.left.map a)) (r.agree.iso Y).hom =
          D.mul (r.agree.iso X).hom (r.right.map a) at hr
        rw [← D.assoc,hn,D.assoc,hr,← D.assoc] }

/-- The precise named Drinfeld quasi-functor factorization, before
fixing the chosen ordinary object map. This does not contain full
faithfulness, reconstruction, or an arbitrary strict dg inverse. -/
def UpToNaturalDrinfeldDescent85
    (A : DG k C) (W : DG k V) (q : Functor C V id) (P : O → Prop)
    (L : DG k D) : Prop :=
  ∀ {f : O → U} {F : Functor C D f},
    Roof A L F → (∀ X, P X → D.IsZero (f X)) →
      ∃ (g : O → U) (J : Functor V D g),
        Nonempty (Natural (q.follow J) F) ∧ Nonempty (Roof W L J)

/-- When q is the selected genuine Verdier enhancement, the named
Drinfeld factorization plus ordinary graded factorization yields the
exact Descends contract used by periodic recovery. -/
theorem descendsFromOrdinaryAndDrinfeld85
    (r : RoofCalculus q P)
    (grading : ∀ X Y : O, DirectSum.IsInternal (V.space k X Y))
    (ord : Descent q P D) (dg : UpToNaturalDrinfeldDescent85 A W q P L) :
    Descends A W q P L := by
  intro f F a kill
  obtain ⟨G,hG⟩ := ord F kill
  obtain ⟨g,J,⟨n⟩,⟨b⟩⟩ := dg a kill
  let h := naturalOnQuotientFromOrdinaryFactors85 r n hG grading
  exact ⟨G,hG,⟨b.retargetAlongNatural85 h⟩⟩

#print axioms naturalOnQuotientFromOrdinaryFactors85
#print axioms Roof.retargetAlongNatural85
#print axioms descendsFromOrdinaryAndDrinfeld85
end DG
end HigherReconstruction.Periodic.Cat
end
