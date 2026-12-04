import Conformability.DescendantShoreFreedom
import Conformability.PrescribeOddLabels

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {E L R C T X : Type*} [Fintype E] [Fintype C] [Fintype T] [Fintype X]

private theorem split_origin_size (take : C → ℕ) (i : C) :
    (requestClass (Sum.elim id Sigma.fst : C ⊕ (Σ j, Fin (take j)) → C) i).card = 1+take i := by
  classical
  let o : C ⊕ (Σ j, Fin (take j)) → C := Sum.elim id Sigma.fst
  let mk (z : Fin (take i)) : (Σ j, Fin (take j)) := ⟨i,z⟩
  have inj : Function.Injective mk := fun x y eq => eq_of_heq (Sigma.mk.inj_iff.mp eq).2
  have equal : requestClass o i = ({i} : Finset C).disjSum (univ.image mk) := by
    ext z
    rcases z with z|⟨j,y⟩
    · simp [o]
    · simp only [mem_requestClass,o,Sum.elim_inr,inr_mem_disjSum,mem_image,mem_univ,true_and]
      constructor
      · intro h; subst j; exact ⟨y,rfl⟩
      · rintro ⟨z,h⟩; exact (congrArg Sigma.fst h).symm
  change (requestClass o i).card = _
  rw [equal,card_disjSum,card_singleton,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

/-- If sufficiently many additional odd classes are required, splitting
the original matchings leaves enough odd labels free on *every* added
same-shore edge, even if the boundary itself has no unused color. -/
theorem color_from_split_descendants (l : E → L) (r : E → R) (c : E → C) (proper : RequestMatching l r c)
    (H : SimpleGraph T) (atEnds : T → Finset E) (k : ℕ) (degrees : ∀ t, H.degree t ≤ k)
    (twice : ∀ t i, ((atEnds t).filter (fun e => c e = i)).card ≤ 2)
    (O : Finset X) (pmax : O.card ≤ Fintype.card E) (parity : O.card%2 = Fintype.card E%2)
    (occupied : ∀ i, 0 < (requestClass c i).card) (B : ℕ) (sizes : ∀ i, (requestClass c i).card ≤ B)
    (room : Fintype.card C + (univ.filter (fun i => (requestClass c i).card%2 = 0)).card + 2*(k+1) ≤ O.card) :
    ∃ (f : E → X) (g : H.Coloring X), RequestMatching l r f ∧
      (∀ j, (requestClass f j).card%2 = 1 ↔ j ∈ O) ∧ (∀ j, (requestClass f j).card ≤ max B 1) ∧
      ∀ t, g t ∈ O ∧ g t ∉ (atEnds t).image f := by
  classical
  let d (i : C) := (requestClass c i).card
  let U := univ.filter (fun i : C => d i%2 = 0)
  let p := ∑ i, d i%2
  have all : (∑ i, d i) = Fintype.card E := by
    simpa [d,requestClass] using sum_card_fiberwise_eq_card_filter (univ : Finset E) (univ : Finset C) c
  have idn : p+2*(∑ i, d i/2) = Fintype.card E := by
    calc _ = ∑ i, (d i%2 + 2*(d i/2)) := by rw [sum_add_distrib,←mul_sum]
         _ = ∑ i, d i := sum_congr rfl fun i _ => by omega
         _ = _ := all
  have count : p+U.card = Fintype.card C := by
    have ind : U.card = ∑ i, (if d i%2=0 then 1 else 0) := by rw [←card_filter]
    rw [ind,show p = ∑ i, d i%2 from rfl,←sum_add_distrib]
    simpa using sum_congr (s₁ := (univ : Finset C)) (g := fun _ => 1) rfl
      (fun i _ => show d i%2+(if d i%2=0 then 1 else 0)=1 by split <;> omega)
  change Fintype.card C+U.card+2*(k+1) ≤ O.card at room
  let a := (O.card-p)/2
  have inc : p+2*a=O.card := by dsimp [a]; omega
  have cap : a ≤ ∑ i, d i/2 := by omega
  obtain ⟨take,g,_,old,single,odd,cases'⟩ := increase_odd_matchings l r c proper occupied a cap
  let J := C ⊕ (Σ i, Fin (take i))
  let o : J → C := Sum.elim id Sigma.fst
  have every (z : J) : (requestClass g z).card%2=1 := by
    rcases cases' with small|full
    · have h : a ≤ U.card := small.1
      omega
    · exact full z
  have sizeJ : Fintype.card J = O.card := by
    have h := odd.trans inc
    simpa [every,J] using h
  obtain ⟨f,fp,source,fiber⟩ := split_with_origin l r c proper take g old single
  have two (t : T) (i : C) : (((atEnds t).image f).filter (fun j => o j=i)).card ≤ 2 := by
    let B := (atEnds t).filter (fun e => c e=i)
    have sub : ((atEnds t).image f).filter (fun j => o j=i) ⊆ B.image f := by
      intro j hj
      obtain ⟨hit,old'⟩ := mem_filter.mp hj
      obtain ⟨e,he,rfl⟩ := mem_image.mp hit
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,(source e).symm.trans old'⟩,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (twice t i))
  have exc (i : C) (h : (requestClass o i).card=2) : i ∈ U := by
    have one := split_origin_size take i
    change (requestClass o i).card = 1+take i at one
    have remn := every (.inl i)
    have start := old i
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    change (requestClass c i).card%2=0
    omega
  let row (t : T) := ((atEnds t).image f)ᶜ
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have plenty (t) : H.degree t+1 ≤ (row t).card := by
    have avail := descendant_free_count o ((atEnds t).image f) U (two t) exc
    have align : (row t).card = Fintype.card J - ((atEnds t).image f).card := card_compl _
    simp only [card_compl] at avail
    have := degrees t
    omega
  obtain ⟨paint,safe,_⟩ := list_coloring_with_cap H row 1 (Fintype.card T) plenty (by simp)
  have fodd (z : J) : (requestClass f z).card%2=1 := by rw [fiber,every]
  obtain ⟨h,f',hp,ren,par,kept,unused⟩ := prescribe_odd_labels l r f fp O
    (sizeJ.le.trans O.card_le_univ) (by simpa [fodd,J] using sizeJ)
  let paint' := Coloring.mk (G := H) (fun t => h (paint t)) (fun {_ _} xy eq => paint.valid xy (h.injective eq))
  refine ⟨f',paint',hp,par,?_,?_⟩
  · intro j
    by_cases inR : j ∈ Set.range h
    · obtain ⟨z,rfl⟩ := inR
      rw [kept,fiber]
      rcases z with i|u
      · exact (Nat.le.intro (old i)).trans ((sizes i).trans (le_max_left ..))
      · rw [single]; exact le_max_right ..
    · simp [unused _ inR]
  · intro t
    refine ⟨(par _).mp (by change (requestClass f' (h (paint t))).card%2=1; rw [kept,fodd]),?_⟩
    intro hit
    obtain ⟨e,he,eq⟩ := mem_image.mp hit
    have er := h.injective ((ren e).symm.trans eq)
    exact mem_compl.mp (safe t) (mem_image.mpr ⟨e,he,er⟩)

end Conformability
