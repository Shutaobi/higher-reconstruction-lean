import HigherReconstruction.KUSigned
/-! The raw dg target of the four selected twisted cells.
The whole target table -- not only two separately named products -- uses
one homogeneous cochain basis. No finiteness is claimed of raw cochains. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
open PointRecovery.Morita DiagonalEnriched DiagonalTower
open scoped Classical
universe u v
variable {k : Type u} [Field k] {M : Category.{u,u,v} k} {X : Fin 4 → M.Obj}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4700

/-- The four actual objects, permitting repeats. Matrix rows are
categorical targets. -/
abbrev cell (M : Category.{u,u,v} k) (X : Fin 4 → M.Obj) (i j : Fin 4) (n : ℤ) :=
  (M.dg.hom (X j) (X i)).X n

structure FourBases (M : Category.{u,u,v} k) (X : Fin 4 → M.Obj) where
  index : Fin 4 → Fin 4 → ℤ → Type u
  basis : ∀ i j n, Module.Basis (index i j n) k (cell M X i j n)

namespace FourBases
variable (D : FourBases M X)
abbrev Key := Σ s : Fin 4 × Fin 4 × ℤ, D.index s.1 s.2.1 s.2.2

def addr (i j : Fin 4) (n : ℤ) : D.index i j n ↪ D.Key where
  toFun t := ⟨(i,j,n),t⟩
  inj' := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

def put (i j : Fin 4) (n : ℤ) : cell M X i j n →ₗ[k] Letters k D.Key :=
  (Finsupp.lmapDomain k k (D.addr i j n)).comp (D.basis i j n).repr.toLinearMap

def read (i j : Fin 4) (n : ℤ) : Letters k D.Key →ₗ[k] cell M X i j n :=
  (D.basis i j n).repr.symm.toLinearMap.comp
    (Finsupp.lcomapDomain (D.addr i j n) (D.addr i j n).injective)

theorem read_put (i j : Fin 4) (n : ℤ) (x : cell M X i j n) :
    D.read i j n (D.put i j n x) = x := by
  have e := Finsupp.leftInverse_lcomapDomain_mapDomain (R:=k) (M:=k)
    (D.addr i j n) (D.addr i j n).injective ((D.basis i j n).repr x)
  exact (congrArg (D.basis i j n).repr.symm e).trans ((D.basis i j n).repr.symm_apply_apply x)

theorem read_other {i j r s : Fin 4} {n d : ℤ} (h : (r,s,d) ≠ (i,j,n))
    (x : cell M X r s d) : D.read i j n (D.put r s d x) = 0 := by
  have e : Finsupp.lcomapDomain (R:=k) (M:=k) (D.addr i j n) (D.addr i j n).injective
      (D.put r s d x) = 0 := by
    ext t
    apply Finsupp.mapDomain_notin_range
    rintro ⟨u,q⟩
    exact h (congrArg Sigma.fst q)
  rw [read,LinearMap.comp_apply,e,map_zero]

theorem put_basis (i j : Fin 4) (n : ℤ) (t : D.index i j n) :
    D.put i j n (D.basis i j n t) = Finsupp.single (D.addr i j n t) 1 := by
  simp only [put,LinearMap.comp_apply,LinearEquiv.coe_coe,Module.Basis.repr_self,
    Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

def g (a : D.Key) : ℤ := a.1.2.2 - 1

def diffAt : D.Key → Letters k D.Key
  | ⟨(i,j,n),t⟩ => -D.put i j (n+1) ((M.dg.hom (X j) (X i)).d n (D.basis i j n t))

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

theorem differential (i j : Fin 4) (n : ℤ) (x : cell M X i j n) :
    unary D.raw (D.put i j n x) =
      -D.put i j (n+1) ((M.dg.hom (X j) (X i)).d n x) := by
  have e : (unary D.raw).comp (D.put i j n) =
      -(D.put i j (n+1)).comp ((M.dg.hom (X j) (X i)).d n) := by
    apply (D.basis i j n).ext
    intro t
    rw [LinearMap.comp_apply,D.put_basis,unary_single]
    rfl
  exact LinearMap.congr_fun e x

theorem product (i j l : Fin 4) (p q : ℤ) (x : cell M X i j p) (y : cell M X j l q) :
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

theorem differential_read (i j : Fin 4) (n : ℤ) (v : Letters k D.Key) :
    D.read i j (n+1) (unary D.raw v) = -(M.dg.hom (X j) (X i)).d n (D.read i j n v) := by
  have e : (D.read i j (n+1)).comp (unary D.raw) =
      -((M.dg.hom (X j) (X i)).d n).comp (D.read i j n) := by
    apply Finsupp.lhom_ext
    rintro ⟨⟨r,s,d⟩,t⟩ a
    let x : cell M X r s d := a • D.basis r s d t
    have hx : Finsupp.single (⟨(r,s,d),t⟩ : D.Key) a = D.put r s d x := by
      simp [x,D.put_basis,addr]
    rw [hx,LinearMap.comp_apply,D.differential,map_neg,LinearMap.neg_apply,LinearMap.comp_apply]
    by_cases h : (r,s,d) = (i,j,n)
    · obtain ⟨rfl,rfl,rfl⟩ : r=i ∧ s=j ∧ d=n := by simpa using h
      rw [D.read_put,D.read_put]
    · have g : (r,s,d+1) ≠ (i,j,n+1) := by simpa using h
      rw [D.read_other g,D.read_other h,map_zero]
  exact LinearMap.congr_fun e v

#print axioms cell
#print axioms FourBases
#print axioms Key
#print axioms addr
#print axioms put
#print axioms read
#print axioms read_put
#print axioms read_other
#print axioms put_basis
#print axioms g
#print axioms diffAt
#print axioms prodAt
#print axioms raw
#print axioms differential
#print axioms product
#print axioms differential_read
end FourBases
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
