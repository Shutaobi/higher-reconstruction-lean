import HigherReconstruction.DiagonalPaintLinear

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights
open Prism
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {W : Prism.Odd D} {t : k}
    {B : Table.{u,max u v,0} k Bool} {x y z m : Bool}
    {p q n : ℤ}
set_option maxHeartbeats 800000
set_option maxRecDepth 4000


def Slots (f : Prism.Path k A → L k A) : Prop :=
  ∀ (u v : Prism.Path k A) (i : Bool), Lin (fun a => f (u++(a,i)::v))

theorem tensor_append (u v : Prism.Path k A) : tensor (u++v) = tensor u * tensor v := by
  simp [tensor]

theorem labels_slot (u v : Prism.Path k A) (i : Bool) (a : L k A) :
    labels (u++(a,i)::v) = labels u ++ i :: labels v := by simp [labels]

theorem ev_slots (F : Prism.Family k A) (i : Bool) : Slots (ev F i) := by
  intro u v j
  constructor
  · intro a b
    simp only [ev,labels_slot,tensor_append,tensor_cons,map_add,add_mul,mul_add]
  · intro s a
    simp only [ev,labels_slot,tensor_append,tensor_cons,map_smul,smul_mul_assoc,mul_smul_comm]

def Pure (w : Prism.Path k A) := ∀ z ∈ w, ∃ i, z.1 = letter₀ k i

theorem Pure.tail {w : Prism.Path k A} {x : L k A × Bool} (h : Pure (x::w)) : Pure w :=
  fun _ hz => h _ (List.mem_cons_of_mem _ hz)

theorem Pure.snoc {w : Prism.Path k A} (h : Pure w) (i : Bool) (a : A) :
    Pure (w++[(letter₀ k a,i)]) := by
  intro z hz
  rcases List.mem_append.mp hz with h1|h1
  · exact h z h1
  · rw [List.mem_singleton.mp h1]; exact ⟨_,rfl⟩

theorem Slots.ext {f h : Prism.Path k A → L k A} (F : Slots f) (H : Slots h)
    (e : ∀ w, Pure w → f w = h w) (w : Prism.Path k A) : f w = h w := by
  suffices ∀ u, Pure u → f (u++w) = h (u++w) from this [] (by simp [Pure])
  induction w with
  | nil => simpa using e
  | cons a w ih =>
    intro u hu
    apply congrFun ((F u w a.2).ext (H u w a.2) ?_) a.1
    intro b
    simpa using ih _ (hu.snoc a.2 b)

#print axioms ev_slots
#print axioms Slots.ext
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end
