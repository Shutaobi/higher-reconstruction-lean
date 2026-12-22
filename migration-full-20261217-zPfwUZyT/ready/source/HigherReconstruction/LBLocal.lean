import HigherReconstruction.LBCompose

/-! Only forward and reverse transfers to a single local dg model are
used to change a chosen marked minimal frame at a repeated vertex.
The two choices have the same quotient of cycles, not necessarily the
same sections, Taylor coefficients, word spaces, or index types. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor
open BarTriangular BarCoderivation BarVariation HHBarMap COS
open ContactDescent.Small ContactDescent.Small.SelectedCells
universe u
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4200
variable {k : Type u} [Field k] {X Y : Live k}
  {F : ∀ X : Live k, Frame X} {p : Zigzag X.val Y.val}
variable {Q R : Frame X} {U V : Frame Y}

def local_compare {A : Type u} (u : A) (w : A → ℤ) (d : Module.End k (Words k A))
    (up : List Q.I → Letters k A)
    (down : List A → Letters k R.I)
    (su : Strict Q.unit u up) (sd : Strict u R.unit down)
    (gu : Graded Q.wt w up) (gd : Graded w R.wt down)
    (bu : (expand up).comp Q.d = d.comp (expand up))
    (bd : (expand down).comp d = R.d.comp (expand down))
    (C : Type u) [AddCommGroup C] [Module k C]
    (ι : C →ₗ[k] Letters k A) (cls : C →ₗ[k] (Π₀ i : ℤ, H X.val i))
    (l : Letters k Q.I →ₗ[k] C)
    (read_l : ι.comp l = unary up)
    (read_c : cls.comp l = Q.mark.toLinearMap)
    (read_r : (unary down).comp ι = R.mark.symm.toLinearMap.comp cls) :
    Typed Q R (.nil X.val) := by
  have hm : unary (through up down) = (inFrames Q R (.nil X.val)).toLinearMap := by
    rw [trivial_frame]
    rw [Anchor.first,← read_l,← LinearMap.comp_assoc,read_r,LinearMap.comp_assoc,read_c]
    rfl
  have g (i : ℤ) : (project R.wt i).comp (expand (through up down)) =
      (expand (through up down)).comp (project Q.wt i) := by
    rw [bar,← LinearMap.comp_assoc,expand_commutes_project down w R.wt gd i,
      LinearMap.comp_assoc,expand_commutes_project up Q.wt w gu i,LinearMap.comp_assoc]
  exact ⟨through up down,through_empty _ _, strict _ _ su sd,hm,
    chain _ _ _ _ _ bu bd,g,inverse_grade Q.wt R.wt _ _ hm g⟩

def rebase (T : Transfers F (X:=X) (Y:=Y) p)
    (a : Typed Q (F X) (.nil X.val)) (b : Typed (F Y) U (.nil Y.val)) :
    Typed Q U p :=
  ((typed_of_frames T _ _ rfl rfl).before a).after b

#print axioms local_compare
#print axioms rebase
end HigherReconstruction.HHPrimitive.Anchor
end
