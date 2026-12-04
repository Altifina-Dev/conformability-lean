import Conformability.SeparatorFreeShoreVertices
import Conformability.SeparatorOppositePairs
import Conformability.SingleLargeOpposite

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private shore_card_upper from Conformability.SingleLargeOpposite

private theorem bounded_separator_integer (s₀ : ℕ) :
    ∃ K D₀ : ℕ, 0<K ∧ ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))), ExtremalSaturated Y c →
      D₀≤D → (∀ v, G.degree v≤D) → Fintype.card V+1≤2*D →
      D+1+deficiency G D≤Fintype.card V → K*(2*D-Fintype.card V)≤D →
      ∀ i, K*(sz c i)≤D → ∀ A B S : Finset V, S.card≤s₀ → Disjoint (cls c i) S →
      Disjoint A B → A∪B=(cls c i∪S)ᶜ → D<2*A.card → D<2*B.card →
      ∃ a∈A, ∃ b∈B, G.Adj a b := by
  classical
  let g := s₀+6
  let K := 100*(g+5)
  let r := 2*K+s₀+3
  have Kpos : 0<K := by dsimp [K];omega
  refine ⟨K,r^2+K^2+4,Kpos,?_⟩
  intro V _ G _ D Y c hc big cap order room smallΓ i smallI A B S ssize is ab cover aLarge bLarge
  by_contra! anti
  let n := Fintype.card V
  let I := cls c i
  let Z := I∪S
  let d := deficiency G D
  let Γ := 2*D-n
  let e := D/K+1
  have dD : d≤D := by dsimp [d];omega
  have nd : n+Γ=2*D := by dsimp [Γ,n];omega
  have gp : 1≤Γ := by dsimp [Γ,n];omega
  have Kbig : K≤D := by nlinarith [Nat.zero_le (r^2),Nat.mul_le_mul_left K (show 1≤K by omega)]
  have Ke : K*e≤2*D := by
    have := Nat.div_mul_le_self D K
    dsimp [e];nlinarith
  have eK : K≤e := by
    have sq : K*K≤D := by nlinarith [Nat.zero_le (r^2)]
    exact (Nat.le_div_iff_mul_le Kpos).mpr sq |>.trans (Nat.le_add_right _ _)
  have sizeI : I.card≤e := ((Nat.le_div_iff_mul_le Kpos).mpr (by rwa [mul_comm] at smallI)).trans (Nat.le_add_right _ _)
  have sizeΓ : Γ≤e := ((Nat.le_div_iff_mul_le Kpos).mpr (by rwa [mul_comm] at smallΓ)).trans (Nat.le_add_right _ _)
  have smallE : 30*e≤D := by
    have k60 : 60≤K := by dsimp [K];omega
    have := Nat.mul_le_mul_right e k60;omega
  have se : S.card+4≤e := by dsimp [K,g] at eK;omega
  have dpos : 0<D := by omega
  have npos : 0<n := by dsimp [n];omega
  have massA : n≤4*A.card := by dsimp [n];omega
  have massB : n≤4*B.card := by dsimp [n];omega
  have amax := shore_card_upper D 4 A B anti massB npos order room
  have bmax := shore_card_upper D 4 B A (fun v hv w hw adj => anti w hw v hv adj.symm) massA npos order room
  have sizeZ : Z.card=I.card+S.card := card_union_of_disjoint is
  have partition : A.card+B.card+Z.card=n := by
    rw [←card_union_of_disjoint ab,cover,card_compl];exact Nat.sub_add_cancel (card_le_univ Z)
  have amin : D≤A.card+3*e := by omega
  have bmin : D≤B.card+3*e := by omega
  have whole : A∪B∪Z=univ := by rw [cover,union_comm];exact union_compl Z
  have az : Disjoint A Z := Finset.disjoint_left.mpr fun w a =>
    mem_compl.mp (cover ▸ mem_union_left B a)
  have bz : Disjoint B Z := Finset.disjoint_left.mpr fun w b =>
    mem_compl.mp (cover ▸ mem_union_right A b)
  have blank : ShoreCount.links G A B=0 := by
    apply sum_eq_zero
    intro w wa
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    exact fun v h => anti w wa v (mem_inter.mp h).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
  have loss : ShoreCount.lost G D A+ShoreCount.lost G D B ≤ d := by
    unfold ShoreCount.lost;rw [←sum_union ab];exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have count := (ShoreCount.two_shore_degree_count G cap order A B Z ab az bz whole
    (by omega) (by omega) (by omega) (by omega) (by omega)).2.2
  rw [blank] at count
  have grows : K<I.card := by
    by_contra! tooSmall
    have zr : Z.card+2 ≤ r := by dsimp [r];omega
    have prod := Nat.mul_le_mul zr (show Z.card+1≤r by omega)
    rw [pow_two] at big
    nlinarith only [big,count,loss,dD,prod,Nat.zero_le (ShoreCount.lost G D Z),Nat.zero_le (ShoreCount.links G Z Z)]
  obtain ⟨F,sub,few,supp⟩ := exists_two_support_witnesses c hc.1
  have ga : S.card+2≤g := by dsimp [g];omega
  have large : 5≤sz c i := by change 5≤I.card;dsimp [K] at grows;omega
  have gi : 2*g+2≤sz c i := by change _≤I.card;dsimp [K] at grows;omega
  have force : 4*(3*g+2)+g+S.card<sz c i := by change _<I.card;dsimp [K] at grows;omega
  obtain ⟨c',ext,sizes,source,fix,x,xa,z,zb,sx,sz',safe⟩ := opposite_shore_free_singletons c hc sub few supp i
    A B S ab cover anti 4 g large ga gi (by dsimp [g];omega) (by dsimp [g];omega) massA massB force cap order room
  have supp' (l) (even : sz c' l%2=0) : ∃ y∈F, c' y≠l := by
    obtain ⟨y,hy,yl⟩ := supp l (by rwa [←sizes l])
    exact ⟨y,hy,by rwa [fix y (mem_union_left _ hy)]⟩
  have cover' : A∪B=(cls c' i∪S)ᶜ := by rwa [source]
  obtain ⟨H,hs,hsize,hgood⟩ := separator_free_shore_vertices c' ext room sub few supp' i
    (by rwa [sizes]) A B S ab cover' anti xa zb sx sz' safe g ga
  let m := min (min H.card ((A∪B)\H).card) (min A.card B.card)
  have charge := separator_shore_charge c' i A B S H (source ▸ is) ab cover' anti hs hgood
    (by rw [sizes];omega) cap Γ nd
  rw [sizes] at charge
  change (I.card-1)*H.card+(S.card+Γ+3)*m≤(I.card+S.card)*D+d at charge
  have gsmall : g≤e := by dsimp [K] at eK;omega
  have gd : g≤D := by omega
  have hs' : H.card+g=D := hsize ▸ Nat.sub_add_cancel gd
  have more := card_sdiff_add_card_eq_card hs
  rw [card_union_of_disjoint ab] at more
  have enough : D≤m+4*e := by dsimp [m];omega
  have per := Nat.mul_le_mul_right m (show S.card+4≤S.card+Γ+3 by omega)
  have mul := Nat.mul_le_mul_left (S.card+4) enough
  have pred : I.card-1+1=I.card := Nat.sub_add_cancel (by change 5≤I.card at large;omega)
  have err1 := Nat.mul_le_mul_right g (show I.card-1≤e by omega)
  have factor : 2*(g+4*(S.card+4))≤K := by dsimp [K,g];omega
  have prod := Nat.mul_le_mul_right e factor
  nlinarith only [charge,hs',per,mul,pred,err1,prod,Ke,dD,dpos]

/-- The bounded-class separator claim from Theorem 3.8, used in §4.1.
Deleting a small optimal color class and a bounded number of other
vertices cannot separate two shores of order greater than D/2. -/
theorem bounded_class_separator (s₀ : ℕ) :
    ∃ ε : ℝ, 0<ε ∧ ∃ D₀ : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V}
      [DecidableRel G.Adj] {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))),
      ExtremalSaturated Y c → D₀≤D → (∀ v, G.degree v≤D) → Fintype.card V+1≤2*D →
      D+1+deficiency G D≤Fintype.card V → ((2*D-Fintype.card V:ℕ):ℝ)≤ε*D →
      ∀ i, (sz c i:ℝ)≤ε*D → ∀ A B S : Finset V, S.card≤s₀ → Disjoint (cls c i) S →
      Disjoint A B → A∪B=(cls c i∪S)ᶜ → D<2*A.card → D<2*B.card →
      ∃ a∈A, ∃ b∈B, G.Adj a b := by
  obtain ⟨K,D₀,hK,solve⟩ := bounded_separator_integer s₀
  have pos : 0<(K:ℝ) := by exact_mod_cast hK
  refine ⟨1/K,by positivity,D₀,?_⟩
  intro V _ G _ D Y c ext large cap order room size i small
  have cast (m : ℕ) (h : (m:ℝ)≤1/K*D) : K*m≤D := by
    have r := mul_le_mul_of_nonneg_left h pos.le
    have eq : (K:ℝ)*(1/K*D)=D := by field_simp
    rw [eq] at r
    exact_mod_cast r
  exact solve c ext large cap order room (cast _ size) i (cast _ small)
end Conformability
