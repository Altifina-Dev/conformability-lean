import Conformability.MoveFullExterior

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [dv : DecidableEq V] (G : SimpleGraph V) [dg : DecidableRel G.Adj]

/-- Orient the cores toward a shore with many deficient vertices, or
remove the deficient vertices from both shores when they are few. -/
theorem choose_full_shore (D a s : ℕ) (cap : ∀ v, G.degree v≤D) (order : Fintype.card V+1≤2*D)
    (clique : ∀ v w, v≠w → G.degree v<D → G.degree w<D → G.Adj v w)
    (A B : Finset V) (ab : Disjoint A B) (la : D≤A.card+a) (lb : D≤B.card+a)
    (da : ∀ v∈A, D≤degreeInto G A v+a) (db : ∀ v∈B, D≤degreeInto G B v+a) (h : a<s) :
    (∃ W X : Finset V, ((W=A ∧ X=B) ∨ (W=B ∧ X=A)) ∧ s≤(W.filter (fun v => G.degree v<D)).card ∧
      D<ShoreCount.lost G D W) ∨
    ∃ L R Y : Finset V, Disjoint L R ∧ Disjoint (L∪R) Y ∧ L∪R∪Y=univ ∧
      (∀ v∈R, G.degree v=D) ∧ ShoreCount.lost G D L≤D ∧
      D≤L.card+(a+s) ∧ D≤R.card+(a+s) ∧
      (∀ v∈L, D≤degreeInto G L v+(a+s)) ∧ (∀ v∈R, D≤degreeInto G R v+(a+s)) ∧
      ((ShoreCount.lost G D L=0 ∧ Y.card≤2*(a+s)) ∨
        (s≤(L.filter (fun v => G.degree v<D)).card ∧ Y.card≤2*a)) := by
  classical
  have vd : dv=Classical.decEq V := Subsingleton.elim _ _
  have gd : dg=Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dv;subst dg
  let bad (W : Finset V) := W.filter (fun v => G.degree v<D)
  let remains (W X : Finset V) := (W∪X)ᶜ
  have third (W X : Finset V) : Disjoint (W∪X) (remains W X) ∧ W∪X∪remains W X=univ :=
    ⟨disjoint_compl_right,union_compl ..⟩
  have room (W X : Finset V) (dis : Disjoint W X) (c : ℕ) (wl : D≤W.card+c) (xl : D≤X.card+c) :
      (remains W X).card≤2*c := by
    have card := congrArg Finset.card (third W X).2
    rw [card_union_of_disjoint (third W X).1,card_union_of_disjoint dis,card_univ] at card
    omega
  have many (W X : Finset V) (orientation : (W=A ∧ X=B) ∨ (W=B ∧ X=A)) (dis : Disjoint W X)
      (wl : D≤W.card+a) (xl : D≤X.card+a) (wd : ∀ v∈W, D≤degreeInto G W v+a)
      (xd : ∀ v∈X, D≤degreeInto G X v+a) (large : s≤(bad W).card) :
      (∃ W X : Finset V, ((W=A ∧ X=B) ∨ (W=B ∧ X=A)) ∧ s≤(bad W).card ∧ D<ShoreCount.lost G D W) ∨
      (∃ L R Y : Finset V, Disjoint L R ∧ Disjoint (L∪R) Y ∧ L∪R∪Y=univ ∧
        (∀ v∈R, G.degree v=D) ∧ ShoreCount.lost G D L≤D ∧ D≤L.card+(a+s) ∧ D≤R.card+(a+s) ∧
        (∀ v∈L, D≤degreeInto G L v+(a+s)) ∧ (∀ v∈R, D≤degreeInto G R v+(a+s)) ∧
        ((ShoreCount.lost G D L=0 ∧ Y.card≤2*(a+s)) ∨ (s≤(bad L).card ∧ Y.card≤2*a))) := by
    by_cases heavy : D<ShoreCount.lost G D W
    · exact .inl ⟨W,X,orientation,large,heavy⟩
    have full (v) (vx : v∈X) : G.degree v=D := by
      by_contra no
      have dv := lt_of_le_of_ne (cap v) no
      have incl : bad W⊆G.neighborFinset v\X := by
        intro w hw
        obtain ⟨ww,dw⟩ := mem_filter.mp hw
        have wx := Finset.disjoint_left.mp dis ww
        exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (clique v w (fun eq => wx (eq ▸ vx)) dv dw),wx⟩
      have count := card_le_card incl
      have eq : (G.neighborFinset v∩X).card=degreeInto G X v := by
        unfold degreeInto;congr 1;ext w;simp [and_comm]
      have n := card_sdiff_add_card_inter (G.neighborFinset v) X
      rw [eq,G.card_neighborFinset_eq_degree] at n
      have := xd v vx;omega
    exact .inr ⟨W,X,remains W X,dis,(third ..).1,(third ..).2,full,by omega,by omega,by omega,
      fun v hv => (wd v hv).trans (by omega),fun v hv => (xd v hv).trans (by omega),.inr ⟨large,room W X dis a wl xl⟩⟩
  by_cases ma : s≤(bad A).card
  · exact many A B (.inl ⟨rfl,rfl⟩) ab la lb da db ma
  by_cases mb : s≤(bad B).card
  · exact many B A (.inr ⟨rfl,rfl⟩) ab.symm lb la db da mb
  let keep (W : Finset V) := W\bad W
  have split (W : Finset V) : W.card=(keep W).card+(bad W).card := by
    have d := card_sdiff_add_card_inter W (bad W)
    rw [inter_eq_right.mpr (filter_subset ..)] at d
    exact d.symm
  have full (W : Finset V) (v) (hv : v∈keep W) : G.degree v=D := by
    obtain ⟨vw,no⟩ := mem_sdiff.mp hv
    have lt : ¬G.degree v<D := fun d => no (mem_filter.mpr ⟨vw,d⟩)
    exact Nat.le_antisymm (cap v) (by omega)
  have inner (W : Finset V) (few : ¬s≤(bad W).card) (den : ∀ v∈W, D≤degreeInto G W v+a) (v) (hv : v∈keep W) :
      D≤degreeInto G (keep W) v+(a+s) := by
    have sub : W.filter (G.Adj v)⊆(keep W).filter (G.Adj v)∪bad W := by
      intro x hx
      obtain ⟨wx,adj⟩ := mem_filter.mp hx
      by_cases xb : x∈bad W
      · exact mem_union_right _ xb
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨wx,xb⟩,adj⟩)
    have count := (card_le_card sub).trans (card_union_le ..)
    change degreeInto G W v≤degreeInto G (keep W) v+(bad W).card at count
    have := den v (mem_sdiff.mp hv).1;omega
  have dis : Disjoint (keep A) (keep B) := ab.mono sdiff_subset sdiff_subset
  have lA : D≤(keep A).card+(a+s) := by have := split A;omega
  have lB : D≤(keep B).card+(a+s) := by have := split B;omega
  have zero : ShoreCount.lost G D (keep A)=0 := sum_eq_zero fun v hv => by rw [full A v hv,Nat.sub_self]
  exact .inr ⟨keep A,keep B,remains (keep A) (keep B),dis,(third ..).1,(third ..).2,full B,by omega,lA,lB,
    inner A ma da,inner B mb db,.inl ⟨zero,room _ _ dis (a+s) lA lB⟩⟩

end Conformability.CrossingSelection
