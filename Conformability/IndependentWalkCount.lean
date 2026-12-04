import Conformability.Walks

/-! An odd walk with both endpoints in an independent set contains an
internal edge outside it. Fixing both ends of that edge saves two free
internal-vertex positions in the walk count. -/

namespace Conformability
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Oriented edges with both endpoints outside a vertex set. -/
noncomputable def outsideDarts (I : Finset V) : Finset (V × V) :=
  (Iᶜ ×ˢ Iᶜ).filter (fun p => G.Adj p.1 p.2)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem odd_walk_has_outside_step (I : Finset V)
    (ind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) {u v : V} (hu : u ∈ I) (hv : v ∈ I)
    (p : G.Walk u v) (odd : Odd p.length) :
    ∃ t, t < p.length ∧ p.getVert t ∉ I ∧ p.getVert (t+1) ∉ I := by
  by_contra! h
  have par (t : ℕ) (ht : t ≤ p.length) : p.getVert t ∈ I ↔ t%2=0 := by
    induction t with
    | zero => simp [hu]
    | succ t ih =>
      have lt : t < p.length := by omega
      have prev := ih lt.le
      have edge := p.adj_getVert_succ lt
      by_cases mm : p.getVert t ∈ I
      · have out : p.getVert (t+1) ∉ I := fun b => ind _ mm _ b edge
        have := prev.mp mm
        simp [out,show (t+1)%2 ≠ 0 by omega]
      · have inc := h t lt mm
        have old : t%2 ≠ 0 := fun z => mm (prev.mpr z)
        exact ⟨fun _ => by omega,fun _ => inc⟩
  have z := (par p.length le_rfl).mp (by simpa using hv)
  rw [Nat.odd_iff] at odd
  omega

/-- In a walk of length k+3 the first and last edges meet I. After fixing
an internal position and an oriented outside edge there are at most n^k
remaining internal-vertex lists, including walks that repeat vertices. -/
theorem odd_walk_count_through_outside_edges (I : Finset V)
    (ind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) {u v : V} (hu : u ∈ I) (hv : v ∈ I)
    (k : ℕ) (odd : Odd (k+3)) :
    (G.finsetWalkLength (k+3) u v).card ≤ (k+1)*(outsideDarts G I).card*(Fintype.card V)^k := by
  classical
  let P := G.finsetWalkLength (k+3) u v
  let E := outsideDarts G I
  let step (q : Fin (k+1)) (p : G.Walk u v) := (p.getVert (q.val+1),p.getVert (q.val+2))
  let family (q : Fin (k+1)) := P.filter (fun p => step q p ∈ E)
  have covers : P ⊆ univ.biUnion family := by
    intro p hp
    have len := SimpleGraph.mem_finsetWalkLength_iff.mp hp
    obtain ⟨t,lt,a,b⟩ := odd_walk_has_outside_step G I ind hu hv p (len ▸ odd)
    have tpos : 0 < t := by
      by_contra! hard
      have zz : t=0 := by omega
      exact a (by simpa [zz] using hu)
    have late : t+1 < p.length := by
      by_contra! last
      have endeq : t+1 = p.length := by omega
      exact b (by simpa [endeq] using hv)
    let q : Fin (k+1) := ⟨t-1,by omega⟩
    have e₁ : q.val+1=t := by dsimp [q];omega
    have e₂ : q.val+2=t+1 := by omega
    refine mem_biUnion.mpr ⟨q,mem_univ _,mem_filter.mpr ⟨hp,?_⟩⟩
    change (p.getVert (q.val+1),p.getVert (q.val+2)) ∈ (Iᶜ ×ˢ Iᶜ).filter _
    rw [e₁,e₂]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_compl.mpr a,mem_compl.mpr b⟩,p.adj_getVert_succ lt⟩
  have bound (q : Fin (k+1)) : (family q).card ≤ E.card*(Fintype.card V)^k := by
    let a : Fin (k+2) := ⟨q.val,by omega⟩
    let b : Fin (k+2) := ⟨q.val+1,by omega⟩
    have ne : b ≠ a := fun e => by have eq := congrArg Fin.val e;dsimp [a,b] at eq;omega
    let S := (univ.erase a).erase b
    have cardS : S.card = k := by simp [S,ne]
    let enc (p : family q) : E × (S → V) :=
      (⟨step q p.val,(mem_filter.mp p.property).2⟩,fun r => p.val.getVert (r.val.val+1))
    have inj : Function.Injective enc := by
      intro p r eq
      have he := congrArg (fun z : E × (S → V) => z.1.val) eq
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      change p.val.getVert (q.val+1) = r.val.getVert (q.val+1) at ha
      change p.val.getVert (q.val+2) = r.val.getVert (q.val+2) at hb
      have lenp := SimpleGraph.mem_finsetWalkLength_iff.mp (mem_filter.mp p.property).1
      have lenr := SimpleGraph.mem_finsetWalkLength_iff.mp (mem_filter.mp r.property).1
      apply Subtype.ext
      apply Walk.ext_getVert_le_length (lenp.trans lenr.symm)
      intro l bound
      by_cases zero : l=0
      · simp [zero]
      by_cases last : l=k+3
      · simpa only [last,← lenp,Walk.getVert_length] using
          (show v=r.val.getVert (k+3) by rw [← lenr,Walk.getVert_length])
      let t : Fin (k+2) := ⟨l-1,by omega⟩
      have lval : t.val+1=l := by dsimp [t];omega
      by_cases ta : t=a
      · have e := congrArg Fin.val ta
        have tt : l=q.val+1 := by dsimp [a,t] at e;omega
        simpa [tt] using ha
      by_cases tb : t=b
      · have e := congrArg Fin.val tb
        have tt : l=q.val+2 := by dsimp [b,t] at e;omega
        simpa [tt] using hb
      have ts : t ∈ S := by simp [S,ta,tb]
      have h := congrArg (fun z : E × (S → V) => z.2 ⟨t,ts⟩) eq
      change p.val.getVert (t.val+1) = r.val.getVert (t.val+1) at h
      simpa only [lval] using h
    have h := Fintype.card_le_of_injective enc inj
    simpa [Fintype.card_prod,Fintype.card_fun,cardS] using h
  calc
    _ ≤ (univ.biUnion family).card := card_le_card covers
    _ ≤ (univ : Finset (Fin (k+1))).card * (E.card*(Fintype.card V)^k) :=
      card_biUnion_le_card_mul _ _ _ (fun q _ => bound q)
    _ = _ := by simp [E,mul_assoc]
end Conformability
