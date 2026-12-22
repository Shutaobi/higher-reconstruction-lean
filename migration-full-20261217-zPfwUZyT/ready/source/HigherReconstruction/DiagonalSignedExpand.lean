import HigherReconstruction.DiagonalSignedRead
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


variable (f : TermsAt (Table.single U) (p+1))

/-- Evaluate at all basis words, with arity zero included. -/
def atBasis (w : List A) : L k A :=
  N.encode _ (f (glyphs N w) rfl)

def expand : Co k A := Finsupp.linearCombination k
  (fun w : FreeMonoid A => atBasis N f (FreeMonoid.toList w))

theorem expand_word (w : List A) : expand N f (word w) = atBasis N f w := by
  let b : FreeMonoid A → L k A := fun v => atBasis N f (FreeMonoid.toList v)
  change (Finsupp.linearCombination k b) (Finsupp.single (FreeMonoid.ofList w) 1) =
    b (FreeMonoid.ofList w)
  exact (Finsupp.linearCombination_single (v:=b) k 1 _).trans (one_smul _ _)

theorem weight : Weight g p (expand N f) := by
  intro w
  rw [expand_word,atBasis]
  have e := N.grade (f (glyphs N w) rfl)
  intro b hb
  exact (e b hb).trans (by rw [glyphs_deg];omega)

def literal (u : Walk B x y) : L k A :=
  N.encode _ (f u rfl)

theorem literal_at (u : Walk B x y) (e : u.deg+(p+1)=n) :
    N.encode n (f u e) = literal N f u := by subst n;rfl

theorem extend (j : Walk.Multilinear f) (v : Walk B y z) (u : Walk B x m)
    (a : U.c.X q)
    (h : ∀ b : U.c.X q, ∀ i, N.encode q b = letter₀ k i →
      literal N f (v.append (.cons b u)) = expand N f (spell N (v.append (.cons b u)))) :
    literal N f (v.append (.cons a u)) = expand N f (spell N (v.append (.cons a u))) := by
  obtain ⟨t,ht⟩ := j (p:=q) v u rfl
  let F := (N.encode _).comp t
  let G : U.c.X q →ₗ[k] L k A :=
    { toFun := fun b => expand N f (spell N v * (letter (N.encode q b) * spell N u))
      map_add' := fun b c => by rw [map_add,map_add,add_mul,mul_add,map_add]
      map_smul' := fun s b => by
        change _ = s • _
        rw [map_smul,map_smul,smul_mul_assoc,mul_smul_comm,map_smul] }
  have e (b) : F b = literal N f (v.append (.cons b u)) := by
    dsimp only [F,LinearMap.comp_apply]
    refine (congrArg (N.encode _) (ht b).symm).trans ?_
    exact literal_at N f _ _
  have w (b) : G b = expand N f (spell N (v.append (.cons (z:=y) b u))) := by
    rw [spell_append,spell_cons];rfl
  rw [← e,← w]
  apply (MonoObject.plain N).atom_ext (x:=false) (y:=false) (p:=q)
  intro b i hi
  exact (e b).trans ((h b i hi).trans (w b).symm)

#print axioms weight
#print axioms extend

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
