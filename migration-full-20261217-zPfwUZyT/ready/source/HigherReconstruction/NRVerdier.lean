import HigherReconstruction.NRReindex
import HigherReconstruction.KCCo

/-!
# Up-to-isomorphism suffices for enhanced descent

Neither strict dg leg of the witness roof changes. All conjugation
takes place at H*, using the chosen natural transformation.
-/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
universe u v w
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
variable {k : Type u} [Field k] {O : Type v} {U : Type w} {C V : Cat.{u} O} {D : Cat.{u} U}
  [Enriched k C] [Enriched k V] [Enriched k D]
  {f g : O → U} {G : Functor V D g}
  {A : DG k C} {W : DG k V} {L : DG k D}
  {q : Functor C V id} {P : O → Prop}

namespace Roof
variable (r : Roof W L G) (n : ∀ X, D.Iso (f X) (g X) 0) (h : D.IsoTriangles)

def redirect : Roof W L (G.redirectFunctor n h) where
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
  agree := {
    iso X := (n (r.leftObj X)).comp (r.agree.iso X) (by omega)
    square := by
      intro X Y a
      change D.mul (G.redirect n (r.left.map a))
        (D.mul (n (r.leftObj Y)).hom (r.agree.iso Y).hom) =
        D.mul (D.mul (n (r.leftObj X)).hom (r.agree.iso X).hom) (r.right.map a)
      rw [← D.assoc,G.redirect_square n,D.assoc,← r.left.follow_map G,
        r.agree.square,D.assoc] }

theorem sameArrows :
    (r.redirect n h).p = r.p ∧ (r.redirect n h).t = r.t := ⟨rfl,rfl⟩
end Roof

def UpTo (A : DG k C) (W : DG k V) (q : Functor C V id) (P : O → Prop) (L : DG k D) : Prop :=
  ∀ {f : O → U} {F : Functor C D f}, Roof A L F → (∀ X, P X → D.IsZero (f X)) →
    ∃ (g : O → U) (G : Functor V D g), Nonempty (Natural F (q.follow G)) ∧ Nonempty (Roof W L G)

theorem UpTo.exact (h : D.IsoTriangles) (d : UpTo A W q P L) : Descends A W q P L := by
  intro f F r kill
  obtain ⟨g,G,⟨n⟩,⟨s⟩⟩ := d r kill
  exact ⟨_,Functor.redirect_strict h n,⟨s.redirect (fun X => n.iso X) h⟩⟩

/-- Nullity of the represented quasi-functor restricted to the
full dg subcategory: every right Yoneda column is acyclic, without
assuming a simultaneous natural choice of object contractions. -/
def Roof.NullOn {F : Functor C D f} (r : Roof A L F) (P : O → Prop) : Prop :=
  ∀ X : O, P X → ∀ Z : r.M, Nonempty (C.Iso (r.leftObj Z) X 0) →
    (∃ b ∈ L.chain.raw.W (r.rightObj Z) (r.rightObj Z) (-1),
      L.chain.d _ _ b = L.chain.raw.one (r.rightObj Z)) ∧
    ∀ (Y : U) (i : ℤ), Subsingleton (L.chain.H Y (r.rightObj Z) i)

theorem Roof.null_of_kill {F : Functor C D f} (r : Roof A L F)
    (kill : ∀ X, P X → D.IsZero (f X)) : r.NullOn P := by
  rintro X hX Z ⟨i⟩
  let j := (F.iso i).symm.comp (r.agree.iso Z) (show -(0:ℤ)+0=0 by decide)
  have h : D.IsZero (r.rightObj Z) := by
    have a := D.from_zero (kill X hX) j.hom
    exact j.right.symm.trans (by rw [a,D.mul_zero])
  refine ⟨Interval.contractible L _ h,?_⟩
  intro Y n
  refine ⟨fun u v => (L.cohom Y (r.rightObj Z) n).injective (Subtype.ext ?_)⟩
  exact (D.to_zero h _).trans (D.to_zero h _).symm

def Drinfeld (A : DG k C) (W : DG k V) (q : Functor C V id) (P : O → Prop)
    (L : DG k D) : Prop :=
  ∀ {f : O → U} {F : Functor C D f} (r : Roof A L F), r.NullOn P →
    ∃ (g : O → U) (G : Functor V D g), Nonempty (Natural F (q.follow G)) ∧ Nonempty (Roof W L G)

theorem Drinfeld.up (d : Drinfeld A W q P L) : UpTo A W q P L :=
  fun r kill => d r (r.null_of_kill kill)

end HigherReconstruction.Periodic.Cat.DG
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.Periodic.Cat.DG.Roof.redirect
#print axioms HigherReconstruction.Periodic.Cat.DG.Roof.sameArrows
#print axioms HigherReconstruction.Periodic.Cat.DG.UpTo
#print axioms HigherReconstruction.Periodic.Cat.DG.UpTo.exact
#print axioms HigherReconstruction.Periodic.Cat.DG.Roof.NullOn
#print axioms HigherReconstruction.Periodic.Cat.DG.Roof.null_of_kill
#print axioms HigherReconstruction.Periodic.Cat.DG.Drinfeld
#print axioms HigherReconstruction.Periodic.Cat.DG.Drinfeld.up
