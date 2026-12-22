import HigherReconstruction.JTSingle

/-!
# The weak-dual ambient product contributes exactly one weight per degree

For an ordinary coefficient algebra the internal differential is zero;
the actual differential on the direct-sum carrier then is the signed
word-face map, with no unrestricted product totalization.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
namespace Joint
open Ordinary Pieces.Products

variable {A : Discrete k V} (D : Pointed A) (u : D.UnitAt) (h : Single A 0)

namespace Single

include h in
theorem put_grade (i : ℕ) (x : D.corners.pieces.At i) :
    put (P:=D.corners.pieces) i x ∈ D.bar.C (-(i:ℤ)) :=
  Pieces.single_grade i (h.word D rfl i x)

def embed (i : ℕ) : D.corners.pieces.At i →ₗ[k] (words u).dg.T :=
  (put (P:=D.corners.pieces) i).codRestrict (span D.bar)
    (fun x => contains D.bar _ (put_grade D h i x))

theorem embed_val (i : ℕ) (x : D.corners.pieces.At i) :
    (embed D u h i x).val = put i x := rfl

theorem recover (i : ℕ) (x : D.corners.pieces.At i) :
    (embed D u h i x).val i = x := put_apply _ _

theorem injective (i : ℕ) : Function.Injective (embed D u h i) :=
  Function.LeftInverse.injective (g:=fun a : (words u).dg.T => a.val i) (recover D u h i)

theorem grade (i : ℕ) (x : D.corners.pieces.At i) :
    embed D u h i x ∈ (words u).dg.gr.C (-(i:ℤ)) := put_grade D h i x

theorem unique (i : ℕ) {x : (words u).dg.T} (hx : x∈(words u).dg.gr.C (-(i:ℤ))) :
    embed D u h i (x.val i) = x := by
  apply Subtype.ext
  funext j
  rw [embed_val]
  by_cases he : i=j
  · subst j;rw [put_apply]
  · rw [put_other i j he]
    exact ((h.word D rfl j).other (j:=- (i:ℤ)) (by omega) (hx j)).symm

variable (i : ℕ)

theorem d_succ (x : D.corners.pieces.At (i+1)) :
    (words u).dg.gr.d (embed D u h (i+1) x) =
    embed D u h i (D.cuts.faces.δ i x) := by
  apply Subtype.ext
  change D.cuts.faces.d (put (i+1) x) = put i (D.cuts.faces.δ i x)
  rw [D.cuts.total_d,D.cuts.on_succ,D.corners.pieces.internal_put]
  rw [(h.word D rfl (i+1)).d_zero,map_zero,zero_add]

#print axioms embed
#print axioms unique
#print axioms d_succ
end Single
end Joint
end HigherReconstruction.PCDual
