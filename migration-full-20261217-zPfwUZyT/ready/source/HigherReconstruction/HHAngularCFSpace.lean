import HigherReconstruction.HHAngularCFAngle

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration



namespace Cross
namespace Matrix
open Grid.CFSource


def layout (b m : ℕ) : Fin (vertices b m).length ≃ Vertex b m :=
  Equiv.ofBijective (vertices b m).get
    ⟨List.nodup_iff_injective_get.mp vertices_unique, by
      intro v
      apply List.mem_iff_get.mp
      rw [← List.mem_toFinset,vertices_complete]; exact mem_univ _⟩

abbrev Space (k I : Type) [Field k] [Fintype I] [DecidableEq I] (b m : ℕ) :=
  PiTensorProduct k (fun _ : Fin (vertices b m).length => LP k I)

def word (x : Vertex b m → LP k I) : Space k I b m :=
  PiTensorProduct.tprod k (x ∘ layout b m)

theorem word_smul (r : Vertex b m → k) (x : Vertex b m → LP k I) :
    word (fun v => r v • x v) = (∏ v,r v) • word x := by
  unfold word
  change PiTensorProduct.tprod k (fun i => (r ∘ layout b m) i • (x ∘ layout b m) i) = _
  rw [MultilinearMap.map_smul_univ]
  exact congrArg (· • _) (Equiv.prod_comp (layout b m) r)

theorem word_slot (v : Vertex b m) (r : k) (x y : Vertex b m → LP k I)
    (hv : x v = r • y v) (h : ∀ u, u ≠ v → x u = y u) :
    word x = r • word y := by
  let a := fun u => if u = v then r else 1
  have e : x = fun u => a u • y u := by
    funext u
    by_cases eq : u = v
    · subst u; simpa [a] using hv
    · simp [a,eq,h u eq]
  rw [e,word_smul]
  simp [a]

def operate (F : Vertex b m → Module.End k (LP k I)) : Module.End k (Space k I b m) :=
  PiTensorProduct.lift ((PiTensorProduct.tprod k (s:=fun _ : Fin (vertices b m).length => LP k I)).compLinearMap
    (F ∘ layout b m))

theorem operate_word (F : Vertex b m → Module.End k (LP k I)) (x : Vertex b m → LP k I) :
    operate F (word x) = word (fun i => F i (x i)) := by
  rw [operate,word,PiTensorProduct.lift.tprod,MultilinearMap.compLinearMap_apply]
  rfl

def finish (j : LP k I →ₗ[k] Exterior k I) : Space k I b m →ₗ[k] Exterior k I :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin k (vertices b m).length (Exterior k I)).compLinearMap
    (fun _ => j))

theorem finish_word (j : LP k I →ₗ[k] Exterior k I) (x : Vertex b m → LP k I) :
    finish j (word x) = ((vertices b m).map (j ∘ x)).prod := by
  rw [finish,word,PiTensorProduct.lift.tprod,MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply]
  change (List.ofFn ((j ∘ x) ∘ (vertices b m).get)).prod = _
  rw [← List.map_ofFn,List.ofFn_get]

#print axioms layout
#print axioms word_smul
#print axioms word_slot
#print axioms operate_word
#print axioms finish_word
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
