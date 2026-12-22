import HigherReconstruction.DiagonalSignedSpell
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
    {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
    {x y z m a₀ : Unit} {p q n r t : ℤ}
local notation "B" => (Table.single U)
set_option maxHeartbeats 550000
set_option maxRecDepth 4200


/-- A tensor cochain in suspended degree p and a literal assignment
to homogeneous walks in degree p+1 have the same values at all inputs. -/
def Reads (f : TermsAt B (p+1)) (F : Co k A) : Prop :=
  ∀ {x y : Unit} {n : ℤ} (w : Walk B x y) (h : w.deg+(p+1)=n),
    N.encode n (f w h) = F (spell N w)

variable {F : Co k A} {f : TermsAt (Table.single U) (p+1)}

theorem weight_at (H : Weight g p F) (w : Walk B x y) (e : w.deg+(p+1)=n) :
    Grade g (n-1) (F (spell N w)) := by
  obtain ⟨z,hz,rfl⟩ := expand_symbol H
  rw [show n-1=w.deg+p by omega]
  exact from_word (hz.grade (spell_grade N w))

def read (H : Weight g p F) : TermsAt B (p+1) :=
  fun w e => Classical.choose (N.onto (weight_at N H w e))

theorem reads (H : Weight g p F) : Reads N (read N H) F :=
  fun w e => Classical.choose_spec (N.onto (weight_at N H w e))

variable {N}
theorem Reads.slot (j : Reads N f F) (v : Walk B y z) (u : Walk B x m)
    (h : v.deg+(q-1+u.deg)+(p+1) = n) (a : U.c.X q) :
    N.encode n (Walk.Slot f v u h a) =
      F (spell N v * (letter (N.encode q a) * spell N u)) := by
  rw [Walk.Slot,j _ _,spell_append,spell_cons]

theorem Reads.linear (j : Reads N f F) : Walk.Multilinear f := by
  intro x y z m q n v u h
  refine ⟨{toFun := Walk.Slot f v u h
           map_add' := ?_
           map_smul' := ?_},fun _ => rfl⟩
  · intro a b
    apply N.injective n
    rw [map_add,j.slot,j.slot,j.slot,map_add,map_add,add_mul,mul_add,map_add]
  · intro a b
    apply N.injective n
    change N.encode n (Walk.Slot f v u h (a • b)) = N.encode n (a • Walk.Slot f v u h b)
    rw [map_smul,j.slot,j.slot,map_smul,map_smul,smul_mul_assoc,mul_smul_comm,map_smul]

theorem Reads.unique {g₀ : TermsAt B (p+1)} (j : Reads N f F) (l : Reads N g₀ F) :
    @f = @g₀ := by
  funext x y n v h
  apply N.injective n
  exact (j v h).trans (l v h).symm

theorem Reads.tensor_unique {G : Co k A} (j : Reads N f F) (l : Reads N f G) :
    F = G := by
  apply ext_word
  intro w
  rw [← spell_glyphs N w,← j _ rfl,← l _ rfl]

#print axioms reads
#print axioms Reads.linear
#print axioms Reads.unique
#print axioms Reads.tensor_unique

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
