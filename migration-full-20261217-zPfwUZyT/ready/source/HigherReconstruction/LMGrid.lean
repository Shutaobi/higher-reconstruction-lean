import HigherReconstruction.LLSelected
/-! Actual dg cochains on the selected universal objects, in matrix
word order. Here the unary suspended sign is +d, as at the original
normalized Leg. The signed target with −d is not identified by rfl. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {X : O → M.Obj} {N : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 6100

abbrev cell (M : Category.{0,0,1} k) (X : O → M.Obj) (i j : O) (n : ℤ) :=
  (M.dg.hom (X j) (X i)).X n

structure Grid (M : Category.{0,0,1} k) (X : O → M.Obj) where
  index : O → O → ℤ → Type
  basis : ∀ i j n, Module.Basis (index i j n) k (cell M X i j n)

def choose (M : Category.{0,0,1} k) (X : O → M.Obj) : Grid M X where
  index i j n := Module.Free.ChooseBasisIndex k (cell M X i j n)
  basis i j n := Module.Free.chooseBasis k (cell M X i j n)

namespace Grid
variable (D : Grid M X)
abbrev Key := Σ s : O × O × ℤ, D.index s.1 s.2.1 s.2.2

def addr (i j : O) (n : ℤ) : D.index i j n ↪ D.Key where
  toFun t := ⟨(i,j,n),t⟩
  inj' := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

def put (i j : O) (n : ℤ) : cell M X i j n →ₗ[k] Letters k D.Key :=
  (Finsupp.lmapDomain k k (D.addr i j n)).comp (D.basis i j n).repr.toLinearMap

def read (i j : O) (n : ℤ) : Letters k D.Key →ₗ[k] cell M X i j n :=
  (D.basis i j n).repr.symm.toLinearMap.comp
    (Finsupp.lcomapDomain (D.addr i j n) (D.addr i j n).injective)

theorem read_put (i j : O) (n : ℤ) (x : cell M X i j n) :
    D.read i j n (D.put i j n x) = x := by
  have e := Finsupp.leftInverse_lcomapDomain_mapDomain (R:=k) (M:=k)
    (D.addr i j n) (D.addr i j n).injective ((D.basis i j n).repr x)
  exact (congrArg (D.basis i j n).repr.symm e).trans ((D.basis i j n).repr.symm_apply_apply x)

theorem put_basis (i j : O) (n : ℤ) (t : D.index i j n) :
    D.put i j n (D.basis i j n t) = Finsupp.single (D.addr i j n t) 1 := by
  simp only [put,LinearMap.comp_apply,LinearEquiv.coe_coe,Module.Basis.repr_self,
    Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

def inc : Incidence D.Key O := ⟨fun q => q.1.1,fun q => q.1.2.1⟩
def g (a : D.Key) : ℤ := a.1.2.2 - 1

def diffAt : D.Key → Letters k D.Key
  | ⟨(i,j,n),t⟩ => D.put i j (n+1) ((M.dg.hom (X j) (X i)).d n (D.basis i j n t))

def prodAt : D.Key → D.Key → Letters k D.Key
  | ⟨(i,j,p),a⟩, ⟨(l,r,q),b⟩ =>
    if h : l = j then
      koszulSign k (p-1) • D.put i r (p+q)
        (M.dg.m (show p+q=p+q from rfl) (D.basis i j p a)
          (D.basis j r q (h ▸ b)))
    else 0

def raw : Ops k D.Key
  | [a] => D.diffAt a
  | [a,b] => D.prodAt a b
  | _ => 0

theorem differential (i j : O) (n : ℤ) (x : cell M X i j n) :
    unary D.raw (D.put i j n x) =
      D.put i j (n+1) ((M.dg.hom (X j) (X i)).d n x) := by
  have e : (unary D.raw).comp (D.put i j n) =
      (D.put i j (n+1)).comp ((M.dg.hom (X j) (X i)).d n) := by
    apply (D.basis i j n).ext
    intro t
    rw [LinearMap.comp_apply,D.put_basis,unary_single]
    rfl
  exact LinearMap.congr_fun e x

theorem product (i j l : O) (p q : ℤ) (x : cell M X i j p) (y : cell M X j l q) :
    Rectifier.pair D.raw (D.put i j p x) (D.put j l q y) =
      koszulSign k (p-1) • D.put i l (p+q) (M.dg.m rfl x y) := by
  have e : (Rectifier.pair D.raw).compl₁₂ (D.put i j p) (D.put j l q) =
      koszulSign k (p-1) • (M.dg.m (a:=X l) (b:=X j) (c:=X i)
        (show p+q=p+q from rfl)).compr₂ (D.put i l (p+q)) := by
    apply (D.basis i j p).ext
    intro s
    apply (D.basis j l q).ext
    intro t
    rw [LinearMap.compl₁₂_apply,D.put_basis,D.put_basis,Rectifier.pair_single]
    simp only [raw,prodAt,addr,dif_pos True.intro,
      LinearMap.smul_apply,LinearMap.compr₂_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun e x) y

def supported (i j : O) (n : ℤ) (v : Letters k D.Key) : Prop :=
  ∀ a ∈ v.support, a.1 = (i,j,n)

theorem put_read {i j : O} {n : ℤ} {v : Letters k D.Key}
    (h : D.supported i j n v) : D.put i j n (D.read i j n v) = v := by
  have range : ∀ a : D.Key, a.1 = (i,j,n) → a ∈ Set.range (D.addr i j n) := by
    rintro ⟨s,t⟩ hs
    change s = (i,j,n) at hs
    subst s
    exact ⟨t,rfl⟩
  simp only [put,read,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,Finsupp.lmapDomain_apply]
  ext a
  by_cases ha : a ∈ Set.range (D.addr i j n)
  · obtain ⟨b,rfl⟩ := ha
    exact Finsupp.mapDomain_apply (D.addr i j n).injective _ b
  · rw [Finsupp.mapDomain_notin_range _ _ ha]
    exact (Finsupp.notMem_support_iff.mp (fun e => ha (range a (h a e)))).symm


#print axioms product
#print axioms put_read
end Grid

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
