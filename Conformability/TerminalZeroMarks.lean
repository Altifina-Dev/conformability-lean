import Conformability.TerminalOppositeCharges

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private row_avoids from Conformability.TerminalOppositeCharges

/-- With no marked pairs the two odd shore orders agree. Counting the
missing incidences at the independent source class excludes both orders. -/
theorem terminal_zero_marks_impossible {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (c : G.Coloring (Fin (D+1))) (i : Fin (D+1))
    (large : 5 ≤ sz c i) (id : sz c i ≤ D) (oddI : sz c i%2=1) (oddN : Odd (Fintype.card V))
    (cap : ∀ v, G.degree v ≤ D) (A B : Finset V) (dis : Disjoint A B)
    (cover : A ∪ B=(cls c i)ᶜ) (anti : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b)
    (oddA : Odd A.card) (oddB : Odd B.card)
    (aSize : D-sz c i+1≤A.card ∧ A.card≤D-sz c i+2)
    (bSize : D-sz c i+1≤B.card ∧ B.card≤D-sz c i+2)
    (aClique : A.card=D-sz c i+2 → ∀ u ∈ A, ∀ v ∈ A, u≠v → G.Adj u v)
    (bClique : B.card=D-sz c i+2 → ∀ u ∈ B, ∀ v ∈ B, u≠v → G.Adj u v)
    (dense : ∀ v ∈ A ∪ B, sz c i≤(classNeighbors c v i).card+1)
    (budget : Fintype.card V=sz c i+D+deficiency G D) : False := by
  classical
  let I := cls c i
  let W := A ∪ B
  let N (v : V) := (classNeighbors c v i).card
  let m (v : V) := I.card-N v
  let r (v : V) := D-G.degree v
  let d := deficiency G D
  let k := D-I.card
  have split := card_union_of_disjoint dis
  have count : W.card+I.card=Fintype.card V := by
    change (A ∪ B).card+I.card=_
    rw [cover,card_compl]
    exact Nat.sub_add_cancel (card_le_univ I)
  change Fintype.card V=I.card+D+d at budget
  have wcount : W.card=D+d := by omega
  change D-I.card+1≤A.card ∧ A.card≤D-I.card+2 at aSize
  change D-I.card+1≤B.card ∧ B.card≤D-I.card+2 at bSize
  have size : A.card=B.card := by
    obtain ⟨a,ha⟩ := oddA
    obtain ⟨b,hb⟩ := oddB
    omega
  have ns (v : V) : classNeighbors c v i = G.neighborFinset v ∩ I := by
    ext x
    simp [classNeighbors,I,cls]
  have nj (v : V) : N v ≤ I.card := by dsimp [N];rw [ns];exact card_le_card inter_subset_right
  have hits (v : V) : m v+N v=I.card := Nat.sub_add_cancel (nj v)
  have miss := sum_congr (s₁:=W) rfl (fun v _ => hits v)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at miss
  have transpose : (∑ v ∈ W, N v) = ∑ v ∈ I, G.degree v := by
    have row (v : V) : N v = ∑ x ∈ I, (if G.Adj x v then 1 else 0) := by
      rw [←card_filter]
      apply congrArg Finset.card
      ext x
      simp only [I,cls,classNeighbors,mem_filter,mem_univ,true_and,G.mem_neighborFinset]
      exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩
    simp_rw [row]
    rw [sum_comm]
    apply sum_congr rfl
    intro v hv
    rw [←card_filter]
    have eq : W.filter (G.Adj v) = G.neighborFinset v := by
      ext w
      simp only [mem_filter,G.mem_neighborFinset,and_iff_right_iff_imp]
      intro edge
      rw [show W=Iᶜ from cover]
      exact mem_compl.mpr (fun iw => c.valid edge ((mem_filter.mp hv).2.trans (mem_filter.mp iw).2.symm))
    rw [eq,card_neighborFinset_eq_degree]
  have source := sum_congr (s₁:=I) rfl (fun v _ => (show r v+G.degree v=D from Nat.sub_add_cancel (cap v)))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,←transpose] at source
  have loss : (∑ v ∈ I, r v)+(∑ v ∈ W, r v)=d := by
    rw [show W=Iᶜ from cover,sum_add_sum_compl]
    rfl
  have missing : (∑ v ∈ W, m v)=I.card*d+∑ v ∈ I, r v := by nlinarith
  have kg : k+I.card=D := Nat.sub_add_cancel id
  by_cases small : A.card=k+1
  · have row (T T' : Finset V) (cov : T ∪ T'=Iᶜ) (an : ∀ a ∈ T, ∀ b ∈ T', ¬G.Adj a b)
        (ts : T.card=k+1) (v : V) (vt : v∈T) : m v≤r v := by
      have h := row_avoids c i T T' cov an v vt {v} (singleton_subset_iff.mpr vt)
        (by intro w hw;rw [mem_singleton.mp hw];exact G.loopless.irrefl v)
      rw [card_singleton,ts] at h
      change G.degree v+1≤k+1+N v at h
      dsimp [m,r];omega
    have low := sum_le_sum (s:=W) (fun v hv => (mem_union.mp hv).elim
      (row A B cover anti small v)
      (row B A (by rwa [union_comm]) (fun x hx y hy e => anti y hy x hx e.symm) (size ▸ small) v))
    have ld : 2*d ≤ I.card*d := Nat.mul_le_mul_right d (show 2≤I.card by change 5≤I.card at large;omega)
    have dz : d=0 := by omega
    obtain ⟨n,hn⟩ := oddN
    obtain ⟨a,ha⟩ := oddA
    change I.card%2=1 at oddI
    omega
  have as : A.card=k+2 := by change k+1≤A.card ∧ A.card≤k+2 at aSize;omega
  have bs : B.card=k+2 := size ▸ as
  have row (T : Finset V) (ti : T ⊆ W) (ts : T.card=k+2)
      (cl : ∀ a ∈ T, ∀ b ∈ T, a≠b → G.Adj a b) (v : V) (vt : v∈T) : r v=0 ∧ m v=1 := by
    have far : Disjoint T I := Finset.disjoint_left.mpr fun w wt => mem_compl.mp (cover ▸ ti wt)
    have dN : Disjoint (T.erase v) (classNeighbors c v i) := far.mono (erase_subset _ _)
      (fun w h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
    have sub : T.erase v ∪ classNeighbors c v i ⊆ G.neighborFinset v := by
      intro w hw
      rcases mem_union.mp hw with a|b
      · obtain ⟨ne,wt⟩ := mem_erase.mp a
        exact (G.mem_neighborFinset _ _).mpr (cl v vt w wt ne.symm)
      · exact (mem_filter.mp b).1
    have b := card_le_card sub
    rw [card_union_of_disjoint dN,card_neighborFinset_eq_degree] at b
    change (T.erase v).card+N v≤G.degree v at b
    have e := card_erase_add_one vt
    have h := dense v (ti vt)
    change I.card≤N v+1 at h
    have cc := cap v
    dsimp [r,m];change 5≤I.card at large;omega
  have per (v : V) (hv : v∈W) : r v=0 ∧ m v=1 := (mem_union.mp hv).elim
    (row A subset_union_left as (aClique as) v) (row B subset_union_right bs (bClique bs) v)
  have lo : (∑ v ∈ W, r v)=0 := sum_eq_zero fun v hv => (per v hv).1
  have mx : (∑ v ∈ W, m v)=W.card := by simpa using sum_const_nat (s:=W) (f:=m) (m:=1) (fun v hv => (per v hv).2)
  have total : d*(I.card+1)=2*A.card := by
    change W.card=_ at split
    nlinarith
  obtain ⟨a,ha⟩ := oddA
  obtain ⟨n,hn⟩ := oddN
  change I.card%2=1 at oddI
  have evD : d=2*(d/2) := by omega
  have evI : I.card+1=2*((I.card+1)/2) := by omega
  rw [evD,evI] at total
  have mult : 4*((d/2)*((I.card+1)/2))=2*A.card := by nlinarith
  omega
end Conformability
