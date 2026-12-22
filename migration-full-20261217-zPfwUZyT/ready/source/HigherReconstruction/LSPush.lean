import HigherReconstruction.LRPut
import HigherReconstruction.KXMark

/-! The chosen raw twisted retractions go through exactly the
mixed projection already used for both endomorphism zigzags.
No separate endomorphism restriction is introduced here. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj} {N : ℕ}
    (S : ShiftRows D E T)

variable {S} {L : Layout Slot.{0} N} {a b : Fin 4} {o : Slot.{0}}
    {M : Ops k S.labels.Label}

structure Half (S : ShiftRows D E T) (L : Layout Slot.{0} N) (o : Slot.{0}) (a b : Fin 4)
    (M : Ops k S.labels.Label) where
  delta : Mat k S.labels.Label N
  x : Mat k S.labels.Label N
  y : Mat k S.labels.Label N
  hom : Mat k S.labels.Label N
  ident : Mat k S.labels.Label N
  strict : Upper delta
  mc : curved M delta = 0
  dx : SelectedCells.diff M 0 delta x = 0
  dy : SelectedCells.diff M delta 0 y = 0
  back : SelectedCells.diff M 0 0 hom = SelectedCells.comp M 0 delta 0 x y - ident
  delta_at : At L S.matrixIncidence S.labels.degree b b 0 delta
  x_at : At L S.matrixIncidence S.labels.degree a b (-1) x
  y_at : At L S.matrixIncidence S.labels.degree b a (-1) y
  hom_at : At L S.matrixIncidence S.labels.degree a a (-2) hom
  ident_at : At L S.matrixIncidence S.labels.degree a a (-1) ident
  mark : ActiveRows.Mark L S.unitLabel o a ident

namespace RawTw
variable (R : RawTw S L o a b) (F : Projection S M)
    (m : ContactDescent.Small.Minimal S.labels.degree M)

theorem ident_eq :
    slot F.f 0 0 R.ident = ActiveRows.atom R.r R.r (S.unitLabel o) := by
  funext i j
  rw [slot,splice_empty,ident,ActiveRows.atom,ActiveRows.atom]
  by_cases p : R.r=i
  · subst i
    by_cases q : R.r=j
    · subst j
      simp only [if_true,letter_single,one_smul,taylor_word]
      exact (F.strict o).unit
    · simp [q]
  · simp [p]

def push : Half S L o a b M := by
  have q : At L (inc S) (g S) a a 0 (0 : Mat k (Letter S) N) :=
    ⟨fun i j s hs => by simp at hs,fun i j s hs => by simp at hs⟩
  have z : curved (raw S) (0 : Mat k (Letter S) N) = 0 := by
    rw [← image_eq _ (raw S) rfl,zero_image]
  have ft : IncidenceRow (inc S) S.matrixIncidence F.f := by
    intro w i j p z hz
    exact F.typed p z hz
  have t := FiniteTw.transfer F.chain rfl m.empty ft F.graded R.strict
    R.delta_at.1 R.delta_at.2 R.mc
  have bx : At L S.matrixIncidence S.labels.degree a b (-1) (slot F.f 0 R.delta R.x) :=
    traced_image (splice_traced q.1 q.2 R.delta_at.1 R.delta_at.2 R.x_at.1 R.x_at.2)
      ft F.graded
  have by' : At L S.matrixIncidence S.labels.degree b a (-1) (slot F.f R.delta 0 R.y) :=
    traced_image (splice_traced R.delta_at.1 R.delta_at.2 q.1 q.2 R.y_at.1 R.y_at.2)
      ft F.graded
  have bh : At L S.matrixIncidence S.labels.degree a a (-2) (slot F.f 0 0 R.hom) :=
    traced_image (splice_traced q.1 q.2 q.1 q.2 R.hom_at.1 R.hom_at.2) ft F.graded
  have bc : At L S.matrixIncidence S.labels.degree a a (-2)
      (doubleSlot F.f 0 R.delta 0 R.x R.y) :=
    traced_image (twice_traced q.1 q.2 R.delta_at.1 R.delta_at.2 q.1 q.2
      R.x_at.1 R.x_at.2 R.y_at.1 R.y_at.2) ft F.graded
  have bi : At L S.matrixIncidence S.labels.degree a a (-1) (slot F.f 0 0 R.ident) :=
    traced_image (splice_traced q.1 q.2 q.1 q.2 R.ident_at.1 R.ident_at.2) ft F.graded
  have dx := slot_closed F.chain rfl m.empty upper_zero R.strict q.2 z R.mc R.dx
  have dy := slot_closed F.chain rfl m.empty R.strict upper_zero R.delta_at.2 R.mc z R.dy
  have back := slot_return F.chain rfl m.empty upper_zero R.strict q.2 R.delta_at.2 z R.mc
    R.dx R.dy R.back
  rw [zero_image] at dx dy back
  exact ⟨image F.f R.delta,slot F.f 0 R.delta R.x,slot F.f R.delta 0 R.y,
    slot F.f 0 0 R.hom - doubleSlot F.f 0 R.delta 0 R.x R.y,slot F.f 0 0 R.ident,
    t.upper,t.mc,dx,dy,back,⟨t.typed,t.grade⟩,bx,by',bh.minus bc,bi,
    ⟨R.r,R.singleton,R.object,R.ident_eq F⟩⟩

#print axioms ident_eq
#print axioms push
end RawTw
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj} {N : ℕ}
    (S : ShiftRows D E T)

variable {S} {L : Layout Slot.{0} N} {e t : Slot.{0}} {M : Ops k S.labels.Label}
namespace Half
variable (p : Half S L t 0 2 M) (q : Half S L e 1 3 M)

def cells : TwoGeneration k S.labels.Label N where
  twist i := if i=2 then p.delta else if i=3 then q.delta else 0
  t := p.ident
  e := q.ident
  inT := p.x
  outT := p.y
  homT := p.hom
  inE := q.x
  outE := q.y
  homE := q.hom

theorem diagram : L.Diagram S.matrixIncidence (p.cells q) where
  t_zero := rfl
  e_zero := rfl
  twists i := by
    simp only [cells]
    by_cases g : i=2
    · subst i
      rw [if_pos rfl]
      exact p.delta_at.1
    rw [if_neg g]
    by_cases j : i=3
    · subst i
      rw [if_pos rfl]
      exact q.delta_at.1
    rw [if_neg j]
    intro i j z hz
    simp at hz
  unitT := p.ident_at.1
  unitE := q.ident_at.1
  tIn := p.x_at.1
  tOut := p.y_at.1
  tHom := p.hom_at.1
  eIn := q.x_at.1
  eOut := q.y_at.1
  eHom := q.hom_at.1

theorem valid (m : ContactDescent.Small.Minimal S.labels.degree M) :
    (p.cells q).Valid M S.labels.degree (fun _ => 0) where
  strictly i := by
    simp only [cells]
    split
    · exact p.strict
    split
    · exact q.strict
    exact upper_zero
  twist_grade i := by
    simp only [cells]
    split
    · exact p.delta_at.2
    split
    · exact q.delta_at.2
    intro i j z hz
    simp at hz
  mc i := by
    simp only [cells]
    split
    · exact p.mc
    split
    · exact q.mc
    rw [← image_eq _ M m.empty,zero_image]
  unit_grade := ⟨q.ident_at.2,p.ident_at.2⟩
  t_epi := ⟨p.x_at.2,p.y_at.2,p.hom_at.2⟩
  e_epi := ⟨q.x_at.2,q.y_at.2,q.hom_at.2⟩
  t_in := p.dx
  t_out := p.dy
  t_back := p.back
  e_in := q.dx
  e_out := q.dy
  e_back := q.back

theorem units :
    Nonempty (ActiveRows.Mark L S.unitLabel t 0 (p.cells q).t) ∧
    Nonempty (ActiveRows.Mark L S.unitLabel e 1 (p.cells q).e) :=
  ⟨⟨p.mark⟩,⟨q.mark⟩⟩

#print axioms cells
#print axioms diagram
#print axioms valid
#print axioms units
end Half
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
