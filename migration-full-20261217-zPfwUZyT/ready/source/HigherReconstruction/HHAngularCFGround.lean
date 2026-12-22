import HigherReconstruction.HHAngularCFOrient
/-! One literal list of the effective cubic ground graphs. Both the
operator orientation and the edge measure have the preferred slot
numbering. There is one entry per directed graph, not per array of
flags, and all derivatives within one source use its actual block. -/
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
namespace Cubic
variable {G : Graph b m} {c : Colour b m I} {j : Fin (b+1) → Key I}


def focus (a : Eligible G) (e : Slot b m) : Fin m := Classical.choose (a.target e)

theorem focus_spec (a : Eligible G) (e : Slot b m) :
    G.dst e = .inr (focus a e) := Classical.choose_spec (a.target e)

def build (k : Type) [Field k] (G : Graph b m) (a : Eligible G) (o : Ordering G) :
    Ground k m where
  b := b
  higher := a.higher
  frame := G
  target := focus a
  ground := focus_spec a
  covers t := by
    obtain ⟨e,h⟩ := a.hit t
    exact ⟨e,Sum.inr.inj ((focus_spec a e).symm.trans h)⟩
  val := a.val
  ordering := o
  orientation := divide k G

def item (k : Type) [Field k] (s : Admissible m) : Ground k m :=
  build k (preferred (frame s.2.val)) (s.2.property.prefer _) (preferredOrder _)

def catalogue (k : Type) [Field k] (m : ℕ) : List (Ground k m) :=
  (univ : Finset (Admissible m)).toList.map (item k)

def tag (D : Ground k m) : Σ i : ℕ, Top i m := ⟨D.b,edges D.frame⟩

def code (s : Admissible m) : Σ i : ℕ, Top i m := ⟨s.1.val,s.2.val⟩

theorem tag_item (k : Type) [Field k] (s : Admissible m) :
    tag (item k s) = code s := by
  change Sigma.mk (β:= fun i : ℕ => Top i m) s.1.val (edges (preferred (frame s.2.val))) = _
  rw [preferred,edges_pull,edges_frame]
  rfl

theorem code_injective : Function.Injective (code (m:=m)) := by
  rintro ⟨⟨i,h⟩,⟨s,a⟩⟩ ⟨⟨j,l⟩,⟨t,f⟩⟩ e
  change Sigma.mk i s = (Sigma.mk j t : Σ u : ℕ,Top u m) at e
  obtain ⟨rfl,h⟩ := Sigma.mk.inj e
  cases eq_of_heq h
  rfl

theorem unique (k : Type) [Field k] (m : ℕ) :
    ((catalogue k m).map tag).Nodup := by
  rw [catalogue,List.map_map,show tag ∘ (item k (m:=m)) = code from funext (tag_item k)]
  exact List.Nodup.map code_injective (Finset.nodup_toList _)

theorem occurs (k : Type) [Field k] (s : Top b m) :
    (Sigma.mk b s : Σ u : ℕ, Top u m) ∈ (catalogue k m).map tag ↔ Eligible (frame s) := by
  rw [catalogue,List.map_map,show tag ∘ (item k (m:=m)) = code from funext (tag_item k)]
  constructor
  · intro t
    obtain ⟨⟨⟨i,h⟩,⟨x,a⟩⟩,_,u⟩ := List.mem_map.mp t
    change Sigma.mk i x = (Sigma.mk b s : Σ u : ℕ,Top u m) at u
    obtain ⟨rfl,e⟩ := Sigma.mk.inj u
    cases eq_of_heq e
    exact a
  intro h
  exact List.mem_map.mpr ⟨present h,by simp,rfl⟩

theorem listed (t : Ground k m) (h : t ∈ catalogue k m) :
    serial t.ordering = reverseSlots t.b m ∧ t.orientation = divide k t.frame := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  exact ⟨preferred_serial _,rfl⟩

def selected [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) : Charts K P :=
  ⟨A,o,catalogue k,schedule P o⟩

#print axioms focus_spec
#print axioms tag_item
#print axioms code_injective
#print axioms unique
#print axioms occurs
#print axioms listed
#print axioms selected
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
