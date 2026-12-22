import HigherReconstruction.LMDG
/-! Unsuspended cochains of the actual degree-one image, not formal
variables obeying the twisted differential equation by assumption. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {X : O → M.Obj} {N : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 6100

namespace Grid
variable (D : Grid M X) (L : Layout O N) (a : Fin 4)

local notation "slot" => L.atSlot a

def vector (δ : Mat k D.Key N) (i j : Fin N) : cell M X (slot i) (slot j) 1 :=
  D.read (slot i) (slot j) 1 (δ i j)

theorem placed {δ : Mat k D.Key N} (d : L.Typed D.inc a a δ)
    (g : IsGrade D.g (fun _ => 0) (fun _ => 0) 0 δ) (i j : Fin N) :
    D.put (slot i) (slot j) 1 (D.vector L a δ i j) = δ i j := by
  apply D.put_read
  intro b hb
  obtain ⟨_,_,q,p⟩ := d _ _ _ hb
  have n : b.1.2.2 - 1 = (0:ℤ) := by simpa only [Grid.g,zero_add,sub_zero] using g _ _ _ hb
  exact Prod.ext q (Prod.ext p (show b.1.2.2 = 1 by omega))

theorem flat {δ : Mat k D.Key N} (up : Upper δ) (d : L.Typed D.inc a a δ)
    (g : IsGrade D.g (fun _ => 0) (fun _ => 0) 0 δ) (mc : curved D.raw δ = 0)
    (i j : Fin N) :
    (M.dg.hom (X (slot j)) (X (slot i))).d 1 (D.vector L a δ i j) +
      (∑ v, M.dg.m (show (1:ℤ)+1=1+1 from rfl)
        (D.vector L a δ i v) (D.vector L a δ v j)) = 0 := by
  have f : curved D.raw δ i j = 0 := by rw [mc]; rfl
  rw [dg_curve D δ up,← D.placed L a d g i j,D.differential] at f
  have q (v : Fin N) :
      Rectifier.pair D.raw (δ i v) (δ v j) = D.put (slot i) (slot j) (1+1)
        (M.dg.m (show (1:ℤ)+1=1+1 from rfl) (D.vector L a δ i v) (D.vector L a δ v j)) := by
    calc
      _ = Rectifier.pair D.raw
          (D.put (slot i) (slot v) 1 (D.vector L a δ i v))
          (D.put (slot v) (slot j) 1 (D.vector L a δ v j)) := by
        rw [D.placed L a d g,D.placed L a d g]
      _ = _ := by rw [D.product,sub_self,show koszulSign k 0 = 1 by simp [koszulSign],one_smul]
  simp only [q] at f
  have ph := congrArg (D.read (slot i) (slot j) (1+1)) f
  rw [map_add,D.read_put,map_sum,map_zero] at ph
  simpa only [D.read_put] using ph

theorem row_flat {δ : Mat k D.Key N} (up : Upper δ) (d : L.Typed D.inc a a δ)
    (g : IsGrade D.g (fun _ => 0) (fun _ => 0) 0 δ) (mc : curved D.raw δ = 0)
    (i : Fin N) (S : List (Fin N)) (cut : List.IsSuffix (i::S) (active L a))
    (j : Fin N) :
    (M.dg.hom (X (slot j)) (X (slot i))).d 1 (D.vector L a δ i j) +
      (∑ v, M.dg.m (show (1:ℤ)+1=1+1 from rfl)
        (D.vector L a δ i v) (D.vector L a (keep S δ) v j)) = 0 := by
  refine Eq.trans ?_ (D.flat L a up d g mc i j)
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ S
  · simp only [vector,keep,hv,if_true]
  · have z : δ i v = 0 := by
      rw [← adj S δ i (suffix_closed d up (i::S) cut) up v,offRow,if_neg (by simp [hv])]
    simp only [vector,z,map_zero,LinearMap.zero_apply]

#print axioms flat
#print axioms row_flat
end Grid

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
