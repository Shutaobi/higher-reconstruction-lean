import HigherReconstruction.DiagonalMoritaTransport
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! A specific path between two equally labelled dg tables supplies
compatible H⁰ coordinates on the same labels. The existential result
does not choose a dg functor or add a comparison between other tables.
It retains units and the two Hom components of a chosen projector. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (onH onH_bij)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable (L M : Table.{u,v,w} k S)

structure MarkedPathHZero31 where
  hom (A B : S) : L.Hom A B 0 ≃ₗ[k] M.Hom A B 0
  one (A : S) : hom A A (L.ident A) = M.ident A
  mul {A B C : S} (g : L.Hom B C 0) (f : L.Hom A B 0) :
    hom A C (L.comp (zero_add (0:ℤ)) g f) =
      M.comp (zero_add (0:ℤ)) (hom B C g) (hom A B f)

variable {L M} {N : Table.{u,v,w} k S}

def MarkedPathHZero31.ofArrow (F : L.Arrow M) : MarkedPathHZero31 L M where
  hom A B := LinearEquiv.ofBijective (onH (F.f A B) 0) (onH_bij _ (F.quasi A B) 0)
  one A := F.identity A
  mul g f := F.composition (zero_add (0:ℤ)) g f

def MarkedPathHZero31.symm (F : MarkedPathHZero31 L M) : MarkedPathHZero31 M L where
  hom A B := (F.hom A B).symm
  one A := by
    apply (F.hom A A).injective
    simp only [LinearEquiv.apply_symm_apply, F.one]
  mul {A B C} g f := by
    apply (F.hom A C).injective
    simp only [LinearEquiv.apply_symm_apply, F.mul]

def MarkedPathHZero31.trans (F : MarkedPathHZero31 L M) (G : MarkedPathHZero31 M N) :
    MarkedPathHZero31 L N where
  hom A B := (F.hom A B).trans (G.hom A B)
  one A := by simp only [LinearEquiv.trans_apply, F.one, G.one]
  mul g f := by simp only [LinearEquiv.trans_apply, F.mul, G.mul]

theorem Path.markedHZero31 (P : L.Path M) : Nonempty (MarkedPathHZero31 L M) := by
  induction P with
  | right F => exact ⟨MarkedPathHZero31.ofArrow F⟩
  | symm _ ih =>
    obtain ⟨E⟩ := ih
    exact ⟨E.symm⟩
  | trans _ _ ih jh =>
    obtain ⟨E⟩ := ih
    obtain ⟨F⟩ := jh
    exact ⟨E.trans F⟩

theorem MarkedPathHZero31.map_retract (E : MarkedPathHZero31 L M) {A B : S}
    (i : L.Hom A B 0) (p : L.Hom B A 0)
    (back : L.comp (zero_add (0:ℤ)) p i = L.ident A) :
    M.comp (zero_add (0:ℤ)) (E.hom B A p) (E.hom A B i) = M.ident A :=
  (E.mul p i).symm.trans ((congrArg (E.hom A A) back).trans (E.one A))

theorem MarkedPathHZero31.map_projector (E : MarkedPathHZero31 L M) {A B : S}
    (i : L.Hom A B 0) (p : L.Hom B A 0) :
    M.comp (zero_add (0:ℤ)) (E.hom A B i) (E.hom B A p) =
      E.hom B B (L.comp (zero_add (0:ℤ)) i p) :=
  (E.mul i p).symm

#print axioms Path.markedHZero31
#print axioms MarkedPathHZero31.map_retract
#print axioms MarkedPathHZero31.map_projector
end HigherReconstruction.PointRecovery.Morita.Table
end
