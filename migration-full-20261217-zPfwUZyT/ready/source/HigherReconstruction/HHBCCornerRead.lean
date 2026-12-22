import HigherReconstruction.HHBCAnchorChosen
import HigherReconstruction.HHPrimitiveArray
import HigherReconstruction.HHPrimitiveReindex
/-! Literal inclusions of the chosen endomorphism corners. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.Corner
open BarTriangular BarCoderivation BarVariation HHBarMap
open scoped Classical
universe u
variable {k A B O : Type u} [Field k]

abbrev End (H : Incidence A O) (t : O) := HomLabel H t t
variable (H : Incidence A O) (J : Incidence B O) (t : O)

def letters : Letters k (End H t) →ₗ[k] Letters k A :=
  Finsupp.lmapDomain k k Subtype.val

def incl : Words k (End H t) →ₐ[k] Words k A := diagonal (letters H t)

theorem incl_word (w : List (End H t)) : incl (k:=k) H t (word w) = word (w.map Subtype.val) := by
  have e := diagonal_word (LinearMap.id : Letters k A →ₗ[k] Letters k A) (w.map Subtype.val)
  rw [diagonal_id,AlgHom.id_apply] at e
  rw [incl,diagonal_word,e,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  simp [letters,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

theorem incl_inj : Function.Injective (incl (k:=k) H t) := by
  let r : Letters k A →ₗ[k] Letters k (End H t) :=
    Finsupp.lcomapDomain Subtype.val Subtype.val_injective
  have e : r.comp (letters H t) = LinearMap.id := by
    apply LinearMap.ext
    exact Finsupp.leftInverse_lcomapDomain_mapDomain (R:=k) (M:=k) Subtype.val Subtype.val_injective
  have h := diagonal_comp (letters H t) r
  rw [e,diagonal_id] at h
  exact (show Function.LeftInverse (diagonal r) (incl H t) from
    fun w => congrArg (fun f : Words k (End H t) →ₐ[k] Words k (End H t) => f w) h).injective

/-- Every corner input has the same corner output. This is supplied by
the chosen objectwise transfer; arbitrary table operations do not have it. -/
def Closed (f : List A → Letters k B) : Prop :=
  ∀ (w : List (End H t)) b, b ∈ (f (w.map Subtype.val)).support →
    J.source b = t ∧ J.target b = t

def rows (f : List A → Letters k B) : List (End H t) → Letters k (End J t) :=
  fun w => restrictRow J t t (f (w.map Subtype.val))

theorem read (f : List A → Letters k B) (c : Closed H J t f) (w : List (End H t)) :
    letters J t (rows H J t f w) = f (w.map Subtype.val) := by
  have e : (Finsupp.embDomain ⟨Subtype.val,Subtype.val_injective⟩ (rows H J t f w)) =
      letters J t (rows H J t f w) :=
    Finsupp.embDomain_eq_mapDomain ⟨Subtype.val,Subtype.val_injective⟩ _
  rw [← e]
  exact same_read J t (m := fun _ => f (w.map Subtype.val)) [] (c w)

theorem read_self (f : Ops k A) (c : Closed H H t f) (w : List (End H t)) :
    letters H t (atObject H t f w) = f (w.map Subtype.val) :=
  read H H t f c w

#print axioms incl_inj
#print axioms read
end HigherReconstruction.ContactDescent.Small.SelectedCells.Corner
end
