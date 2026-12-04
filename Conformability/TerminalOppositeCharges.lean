import Conformability.TerminalShoreAllocation
import Conformability.TerminalShoreCount

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private allocate_disjoint_shores from Conformability.TerminalShoreAllocation
open private neighbor_mass from Conformability.TerminalShoreCount

private theorem opposite_injection {V : Type*} [Fintype V] (A B M : Finset V)
    (dis : Disjoint A B) (sub : M ⊆ A ∪ B) (a : M.card≤A.card) (b : M.card≤B.card) :
    ∃ t : M ↪ V, ∀ v, t v ∉ M ∧ (v.val ∈ A ∧ t v ∈ B ∨ v.val ∈ B ∧ t v ∈ A) := by
  classical
  let s (v : M) := decide (v.val∈A)
  have part (v : M) : v.val ∉ A ↔ v.val ∈ B := by
    exact ⟨fun no => (mem_union.mp (sub v.property)).resolve_left no,
      fun vb va => Finset.disjoint_left.mp dis va vb⟩
  let val : M ↪ V := Function.Embedding.subtype _
  have f (T : Finset V) :
      (univ.filter (fun v : M => v.val ∈ T)).card = (M ∩ T).card := by
    have eq : (univ.filter (fun v : M => v.val ∈ T)).map val = M ∩ T := by
      ext w
      simp only [mem_map,mem_filter,mem_univ,true_and,mem_inter]
      exact ⟨fun ⟨v,h,eq⟩ => eq ▸ ⟨v.property,h⟩,fun ⟨m,h⟩ => ⟨⟨w,m⟩,h,rfl⟩⟩
    exact (card_map _).symm.trans (congrArg Finset.card eq)
  have unionEq : (M ∩ A) ∪ (M ∩ B)=M := by
    rw [←inter_union_distrib_left,inter_eq_left.mpr sub]
  have sums := card_union_of_disjoint (dis.mono (inter_subset_right (s₁:=M)) (inter_subset_right (s₁:=M)))
  rw [unionEq] at sums
  have sizeA := card_sdiff_add_card_inter A M
  have sizeB := card_sdiff_add_card_inter B M
  rw [inter_comm A M] at sizeA
  rw [inter_comm B M] at sizeB
  have ns : univ.filter (fun v => s v=false)=univ.filter (fun v : M => v.val∈B) := by
    ext v;simp [s,part]
  have ps : univ.filter (fun v => s v=true)=univ.filter (fun v : M => v.val∈A) := by
    ext v;simp [s]
  obtain ⟨t,loc⟩ := allocate_disjoint_shores s (A \ M) (B \ M) (dis.mono sdiff_subset sdiff_subset)
    (by rw [ns,f];omega) (by rw [ps,f];omega)
  refine ⟨t,?_⟩
  intro v
  by_cases va : v.val∈A
  · have l : t v ∈ B \ M := by simpa [s,va] using loc v
    exact ⟨(mem_sdiff.mp l).2,Or.inl ⟨va,(mem_sdiff.mp l).1⟩⟩
  · have l : t v ∈ A \ M := by simpa [s,va] using loc v
    exact ⟨(mem_sdiff.mp l).2,Or.inr ⟨(part v).mp va,(mem_sdiff.mp l).1⟩⟩

private theorem row_avoids {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : G.Coloring (Fin (D+1))) (i : Fin (D+1)) (A B : Finset V)
    (cover : A ∪ B=(cls c i)ᶜ) (anti : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b)
    (v : V) (va : v∈A) (T : Finset V) (sub : T ⊆ A) (miss : ∀ w ∈ T, ¬ G.Adj v w) :
    G.degree v+T.card ≤ A.card+(classNeighbors c v i).card := by
  classical
  have contained : G.neighborFinset v ⊆ (A \ T) ∪ classNeighbors c v i := by
    intro w hw
    have adj := (G.mem_neighborFinset _ _).mp hw
    by_cases wi : c w=i
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,wi⟩)
    have ab : w∈A ∪ B := by rw [cover];simp [cls,wi]
    have wa := (mem_union.mp ab).resolve_right (fun wb => anti v va w wb adj)
    exact mem_union_left _ (mem_sdiff.mpr ⟨wa,fun wt => miss w wt adj⟩)
  have t := (card_le_card contained).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at t
  have := card_sdiff_add_card_eq_card sub
  omega

/-- Pair every marked vertex with a distinct unmarked vertex on the other
shore. Each pair contributes the two-shore surplus and a further unit for
the marked vertex's missing mate. -/
theorem terminal_opposite_pair_charge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (c : G.Coloring (Fin (D+1))) (i : Fin (D+1))
    (large : 1 ≤ sz c i) (cap : ∀ v, G.degree v ≤ D) (A B M : Finset V)
    (dis : Disjoint A B) (cover : A ∪ B=(cls c i)ᶜ)
    (anti : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b)
    (sub : M ⊆ A ∪ B) (sa : M.card ≤ A.card) (sb : M.card ≤ B.card)
    (mate : ∀ v ∈ M, ∃ w, v ≠ w ∧ ¬G.Adj v w ∧ (v∈A ∧ w∈A ∨ v∈B ∧ w∈B))
    (dense : ∀ v ∈ ((A ∪ B) \ M), sz c i ≤ (classNeighbors c v i).card+1)
    (Γ : ℕ) (order : Fintype.card V+Γ=2*D) :
    (sz c i-1)*((A ∪ B) \ M).card+M.card*(Γ+4) ≤ sz c i*D+deficiency G D := by
  classical
  obtain ⟨t,opp⟩ := opposite_injection A B M dis sub sa sb
  let U := (A ∪ B) \ M
  let T := univ.map t
  let N (v : V) := (classNeighbors c v i).card
  let r (v : V) := D-G.degree v
  let I := sz c i
  have inside : T ⊆ U := by
    intro w hw
    obtain ⟨v,_,rfl⟩ := mem_map.mp hw
    exact mem_sdiff.mpr ⟨(opp v).2.elim (fun h => mem_union_right _ h.2) (fun h => mem_union_left _ h.2),(opp v).1⟩
  have pm : Disjoint M T := Finset.disjoint_left.mpr fun w wm wt => (mem_sdiff.mp (inside wt)).2 wm
  have rsiz : A.card+B.card+I=Fintype.card V := by
    rw [←card_union_of_disjoint dis,cover,card_compl]
    change Fintype.card V-I+I=Fintype.card V
    have hi : I≤Fintype.card V := card_le_univ _
    omega
  have local' (a : V) (ha : a∈A) (b : V) (hb : b∈B) (w : V) (wa : w∈A)
      (aw : a≠w) (miss : ¬G.Adj a w) : I+Γ+3 ≤ N a+N b+r a+r b := by
    have mark := row_avoids c i A B cover anti a ha {a,w} (insert_subset ha (singleton_subset_iff.mpr wa))
      (by intro z hz;rcases (show z=a ∨ z=w by simpa using hz) with rfl|rfl;exact G.loopless.irrefl _;exact miss)
    have other := row_avoids c i B A (by rwa [union_comm]) (fun x hx y hy e => anti y hy x hx e.symm)
      b hb {b} (by simp [hb]) (by intro z hz;rw [mem_singleton.mp hz];exact G.loopless.irrefl _)
    simp [aw] at mark
    simp only [card_singleton] at other
    have h₁ := cap a
    have h₂ := cap b
    dsimp [N,r];omega
  have localB (b : V) (hb : b∈B) (a : V) (ha : a∈A) (w : V) (wb : w∈B)
      (bw : b≠w) (miss : ¬G.Adj b w) : I+Γ+3 ≤ N b+N a+r b+r a := by
    have mark := row_avoids c i B A (by rwa [union_comm]) (fun x hx y hy e => anti y hy x hx e.symm)
      b hb {b,w} (insert_subset hb (singleton_subset_iff.mpr wb))
      (by intro z hz;rcases (show z=b ∨ z=w by simpa using hz) with rfl|rfl;exact G.loopless.irrefl _;exact miss)
    have other := row_avoids c i A B cover anti a ha {a} (by simp [ha])
      (by intro z hz;rw [mem_singleton.mp hz];exact G.loopless.irrefl _)
    simp [bw] at mark
    simp only [card_singleton] at other
    have h₁ := cap b
    have h₂ := cap a
    dsimp [N,r];omega
  have comb (v : M) : I+Γ+3 ≤ N v+N (t v)+r v+r (t v) := by
    obtain ⟨w,vw,miss,loc⟩ := mate v v.property
    rcases (opp v).2 with ab|ba <;> rcases loc with a|b
    · exact local' v ab.1 (t v) ab.2 w a.2 vw miss
    · exact False.elim (Finset.disjoint_left.mp dis ab.1 b.1)
    · exact False.elim (Finset.disjoint_left.mp dis a.1 ba.1)
    · exact localB v ba.1 (t v) ba.2 w b.2 vw miss
  have sums := sum_le_sum (s := (univ : Finset M)) (fun v _ => comb v)
  simp only [sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_coe,sum_add_distrib] at sums
  have pull (f : V → ℕ) : (∑ v : M, f v)=∑ v ∈ M, f v := Finset.sum_coe_sort M f
  have mapped (f : V → ℕ) : (∑ v : M, f (t v))=∑ w ∈ T, f w := by simp [T]
  rw [pull N,pull r,mapped N,mapped r] at sums
  have leftover := sum_le_sum (s := U \ T) (fun w hw => (show I-1≤N w by
    have t' := dense w (mem_sdiff.mp hw).1;change I≤N w+1 at t';omega))
  simp only [sum_const,Nat.nsmul_eq_mul] at leftover
  have mU : Disjoint M U := Finset.disjoint_left.mpr fun _ wm wu => (mem_sdiff.mp wu).2 wm
  have edge : (∑ v ∈ M, N v)+(∑ v ∈ T, N v)+(∑ v ∈ U \ T, N v) ≤ I*D := by
    rw [add_assoc,add_comm (∑ v ∈ T, N v),sum_sdiff inside,←sum_union mU]
    exact (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans (neighbor_mass c i cap)
  have loss : (∑ v ∈ M, r v)+(∑ v ∈ T, r v) ≤ deficiency G D := by
    rw [←sum_union pm];exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have tc : T.card=M.card := by simp [T]
  have count := card_sdiff_add_card_eq_card inside
  have pred : I-1+1=I := by change 1≤I at large;omega
  change (I-1)*U.card+M.card*(Γ+4) ≤ I*D+deficiency G D
  nlinarith
end Conformability
