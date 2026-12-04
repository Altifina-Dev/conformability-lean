import Conformability.TerminalTriples
import Conformability.SeparatorSwap

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap

private theorem pair_in_disjoint_blocks {V K : Type*} [Fintype V] [Fintype K]
    (P : K → Finset V) (dis : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (p : ℕ) (bound : p ≤ ∑ i, (P i).card/2) :
    ∃ (idx : Fin p → K) (e : Fin p × Bool ↪ V), ∀ j b, e (j,b) ∈ P (idx j) := by
  classical
  let U := (i : K) × Fin ((P i).card/2)
  have size : Fintype.card (Fin p) ≤ Fintype.card U := by
    simpa [U,Fintype.card_sigma] using bound
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le size
  let pos (u : U) (b : Bool) : Fin ((P u.1).card) :=
    ⟨2*u.2.val+b.toNat,by have := u.2.isLt;cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega⟩
  let place (u : U) (b : Bool) : P u.1 :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (P u.1))).symm (pos u b)
  let val (t : U × Bool) : V := (place t.1 t.2).val
  have inj : Function.Injective val := by
    rintro ⟨⟨j,r⟩,b⟩ ⟨⟨k,s⟩,a⟩ eq
    have jk : j=k := by
      by_contra ne
      exact Finset.disjoint_left.mp (dis j k ne) (place ⟨j,r⟩ b).property
        (show val (⟨j,r⟩,b) ∈ P k from eq ▸ (place ⟨k,s⟩ a).property)
    subst k
    have ev := Subtype.ext (p := fun v => v ∈ P j) eq
    have posEq := (Fintype.equivFinOfCardEq (Fintype.card_coe (P j))).symm.injective ev
    have n : 2*r.val+b.toNat=2*s.val+a.toNat := congrArg Fin.val posEq
    have rs : r=s := Fin.ext (by cases b <;> cases a <;> simp_all <;> omega)
    have ba : b=a := by cases b <;> cases a <;> simp_all
    subst s;subst a;rfl
  let e : (Fin p × Bool) ↪ V := (pick.prodMap (Function.Embedding.refl Bool)).trans ⟨val,inj⟩
  exact ⟨fun j => (pick j).1,e,fun j b => (place (pick j) b).property⟩

/-- Pair vertices of every outside class on each of the two shores.
This yields the exact number of disjoint nonedges needed for the
terminal marked-pair construction. -/
theorem terminal_marked_pairs {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))) (hc : SaturatedSupported Y c)
    (i : Fin (D+1)) (A B : Finset V) (dis : Disjoint A B) (cover : A ∪ B=(cls c i)ᶜ)
    (p : ℕ) (budget : Fintype.card V=sz c i+D+2*p+deficiency G D) :
    ∃ e : (Fin p × Bool) ↪ V, ∀ j,
      ¬G.Adj (e (j,false)) (e (j,true)) ∧
      ((∀ b, e (j,b) ∈ A) ∨ ∀ b, e (j,b) ∈ B) := by
  classical
  let L := (univ : Finset (Fin (D+1))).erase i
  let K := Fin (D+1) × Bool
  let shore (b : Bool) : Finset V := cond b B A
  let P (k : K) := cls c k.1 ∩ shore k.2
  have dP (j k : K) (ne : j≠k) : Disjoint (P j) (P k) := by
    apply Finset.disjoint_left.mpr
    intro v vj vk
    have jl := (mem_filter.mp (mem_inter.mp vj).1).2
    have kl := (mem_filter.mp (mem_inter.mp vk).1).2
    have sh := (mem_inter.mp vj).2
    have th := (mem_inter.mp vk).2
    apply ne
    apply Prod.ext (jl.symm.trans kl)
    cases e : j.2 <;> cases f : k.2 <;> simp_all [shore]
    all_goals exact Finset.disjoint_left.mp dis (by assumption) (by assumption)
  let cnt (l : Fin (D+1)) := (P (l,false)).card/2+(P (l,true)).card/2
  have row (l : Fin (D+1)) (hl : l ∈ L) :
      sz c l ≤ 1+evenClassIndicator (sz c l)+2*cnt l := by
    have li := (mem_erase.mp hl).1
    have part : P (l,false) ∪ P (l,true) = cls c l := by
      ext v
      change v ∈ (cls c l ∩ A) ∪ (cls c l ∩ B) ↔ _
      simp only [mem_union,mem_inter]
      constructor
      · rintro (h|h) <;> exact h.1
      · intro vc
        have out : v ∈ A ∪ B := by
          rw [cover]
          exact mem_compl.mpr (fun wi => li ((mem_filter.mp vc).2.symm.trans (mem_filter.mp wi).2))
        exact (mem_union.mp out).imp (And.intro vc) (And.intro vc)
    have card := card_union_of_disjoint (dP (l,false) (l,true) (fun e => Bool.false_ne_true (congrArg Prod.snd e)))
    rw [part] at card
    change sz c l = _ at card
    dsimp [cnt];unfold evenClassIndicator;omega
  have sum := sum_le_sum row
  have m := sum_erase_add univ (sz c) (mem_univ i)
  change (∑ l ∈ L, sz c l)+sz c i = ∑ l, sz c l at m
  have mass : (∑ l, sz c l) = Fintype.card V := sum_colorClassSize _
  have ext : (∑ l ∈ L, evenClassIndicator (sz c l)) ≤ deficiency G D :=
    (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans_eq hc.1
  have sl : L.card=D := by simp [L]
  rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one,sl,←mul_sum] at sum
  have pbound : p ≤ ∑ l ∈ L, cnt l := by omega
  have all := pbound.trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  have slots : ∑ k : K, (P k).card/2 = ∑ l, cnt l := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro l _
    rw [Fintype.sum_bool]
    exact add_comm ..
  obtain ⟨idx,e,inside⟩ := pair_in_disjoint_blocks P dP p (slots ▸ all)
  refine ⟨e,?_⟩
  intro j
  have li (b : Bool) := (mem_filter.mp (mem_inter.mp (inside j b)).1).2
  have sh (b : Bool) := (mem_inter.mp (inside j b)).2
  refine ⟨fun edge => c.valid edge ((li false).trans (li true).symm),?_⟩
  cases h : (idx j).2
  · exact Or.inl (fun b => by simpa [shore,h] using sh b)
  · exact Or.inr (fun b => by simpa [shore,h] using sh b)

end Conformability
