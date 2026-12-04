import Conformability.ChooseFullShore

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [dv : DecidableEq V] (G : SimpleGraph V) [dg : DecidableRel G.Adj]

/-- At the terminal order either an original core invokes the large-deficiency
assertion, or the simultaneous moves produce an actual successful cut test.
The two room inequalities concern the initial exceptional-set bounds. -/
theorem terminal_cut_geometry (D a s t ℓ : ℕ) (cap : ∀ v, G.degree v≤D) (order : Fintype.card V+1≤2*D)
    (clique : ∀ v w, v≠w → G.degree v<D → G.degree w<D → G.Adj v w)
    (A B : Finset V) (ab : Disjoint A B) (la : D≤A.card+a) (lb : D≤B.card+a)
    (da : ∀ v∈A, D≤degreeInto G A v+a) (db : ∀ v∈B, D≤degreeInto G B v+a)
    (initial : a<s) (move : s≤t) (clip : t≤ℓ) (scale : 10*(2*(a+s)+t)<D)
    (fewRoom : 4*(2*(a+s))+2+2*(2*(a+s))*(D/t)<t)
    (manyRoom : 4*(2*a)+2+2*(2*a)*(D/s)<s) :
    (∃ W X : Finset V, ((W=A ∧ X=B) ∨ (W=B ∧ X=A)) ∧ s≤(W.filter (fun v => G.degree v<D)).card ∧
      D<ShoreCount.lost G D W) ∨
    (let g := 2*(a+s)+t
     ∃ L R E T : Finset V, Disjoint L R ∧ Disjoint (L∪R) E ∧ L∪R∪E=univ ∧ T⊆E ∧ E.card≤g ∧
       D≤L.card+g ∧ D≤R.card+g ∧ (∀ v∈L, D≤degreeInto G L v+g) ∧ (∀ v∈R, D≤degreeInto G R v+g) ∧
       (∀ v∈T, D≤G.degree v+g) ∧
       D≤ShoreCount.links G L R+∑ v∈T, min (min (G.neighborFinset v∩L).card (G.neighborFinset v∩R).card) ℓ) := by
  classical
  have vd : dv=Classical.decEq V := Subsingleton.elim _ _
  have gd : dg=Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dv;subst dg
  rcases choose_full_shore G D a s cap order clique A B ab la lb da db initial with big|⟨W,X,Y,wx,away,part,full,lost,wl,xl,wden,xden,which⟩
  · exact .inl big
  right
  let c := 2*(a+s)
  let g := c+t
  have yc : Y.card≤c := which.elim And.right (fun h => h.2.trans (by dsimp [c];omega))
  obtain ⟨L,R,E,wl',xr',ey,lr,ly,cover,dl,dr,fullR,bad,loss,both⟩ := move_full_exterior G D c t W X Y
    wx away part yc cap (by dsimp [c];omega) (fun v hv => (wden v hv).trans (by dsimp [c];omega))
    (fun v hv => (xden v hv).trans (by dsimp [c];omega)) full
  have ls := card_le_card wl'
  have rs := card_le_card xr'
  have ec := card_le_card ey
  let T := E.filter (fun v => D-G.degree v≤g)
  have f (m : ℕ) (em : E.card≤m) (k : ℕ) : 4*E.card+2+2*E.card*(D/k)≤4*m+2+2*m*(D/k) := by
    have := Nat.mul_le_mul_right (D/k) (Nat.mul_le_mul_left 2 em)
    omega
  have applyTest (k : ℕ) (kp : 0<k) (kt : k≤t)
      (enough : ShoreCount.lost G D L=0 ∨ k≤(L.filter (fun v => G.degree v<D)).card)
      (room : 4*E.card+2+2*E.card*(D/k)<k) :
      D≤ShoreCount.links G L R+∑ v∈T, min (min (G.neighborFinset v∩L).card (G.neighborFinset v∩R).card) ℓ := by
    have use := full_shore_cut_test G (ℓ:=ℓ) (g:=g) L R E cap order lr (ly.mono_left subset_union_left)
      (ly.mono_left subset_union_right) cover (by dsimp [c] at *;omega) (by dsimp [c] at *;omega)
      (by dsimp [c] at *;omega) fullR (loss.trans_le lost) clique kp (kt.trans clip)
      (fun v hv eq => ⟨kt.trans (both v hv eq).1,kt.trans (both v hv eq).2⟩) enough
      (by dsimp [g,c];omega)
    simpa only [T,sum_filter,min_comm ℓ] using use
  refine ⟨L,R,E,T,lr,ly,cover,filter_subset ..,by change E.card≤c+t;omega,by omega,by omega,
    dl,dr,fun v hv => by have := (mem_filter.mp hv).2;omega,?_⟩
  rcases which with ⟨zero,size⟩|⟨many,size⟩
  · exact applyTest t (by omega) le_rfl (.inl (loss.trans zero)) ((f _ (ec.trans size) t).trans_lt fewRoom)
  · exact applyTest s (by omega) move (.inr (bad ▸ many)) ((f _ (ec.trans size) s).trans_lt manyRoom)

end Conformability.CrossingSelection
