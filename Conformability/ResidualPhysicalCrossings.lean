import Conformability.CrossingReservationBounds
import Conformability.ResidualStarPalettes

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V W C : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {A B : Finset V}

private theorem map_mem (f : H →g G) (inj : Function.Injective f) (e : H.edgeSet) (w : W) :
    f w∈(f.mapEdgeSet e).val ↔ w∈e.val := by
  change f w∈Sym2.map f e.val ↔ _
  rw [Sym2.mem_map]
  exact ⟨fun ⟨v,h,eq⟩ => inj eq ▸ h,fun h => ⟨w,h,rfl⟩⟩

/-- A crossing whose two physical edges survive pulls back along an injective
graph homomorphism, preserving both incidences at the core ends. -/
theorem lift_crossing (p : MarkedCrossing G A B) (f : H →g G) (inj : Function.Injective f)
    (A' B' : Finset W) (left : ∀ w, w∈A' ↔ f w∈A) (right : ∀ w, w∈B' ↔ f w∈B)
    (survives : ∀ e, p.path.Uses e → ∃ d : H.edgeSet, f.mapEdgeSet d=e) :
    ∃ r : MarkedCrossing H A' B',
      (∀ e, r.path.Uses e ↔ p.path.Uses (f.mapEdgeSet e)) ∧ ∀ w, r.path.Touches w ↔ p.path.Touches (f w) := by
  classical
  obtain ⟨first,fEq⟩ := survives _ (Or.inl rfl)
  obtain ⟨last,lEq⟩ := survives _ (Or.inr rfl)
  have pick (e : H.edgeSet) (v : V) (hv : v∈(f.mapEdgeSet e).val) : ∃ w, w∈e.val ∧ f w=v := Sym2.mem_map.mp hv
  obtain ⟨u,uf,ul⟩ := p.path.meet
  obtain ⟨u',uf',eu⟩ := pick first u (fEq ▸ uf)
  let path : CrossingPathEdges H := ⟨first,last,u',uf',(map_mem f inj last u').mp (lEq ▸ eu ▸ ul)⟩
  have ps := (p.left _ p.start (Or.inl rfl)).mpr ⟨rfl,rfl⟩
  have pe := (p.right _ p.finish (Or.inr rfl)).mpr ⟨rfl,rfl⟩
  obtain ⟨x,_,ex⟩ := pick first p.start.val (fEq ▸ ps)
  obtain ⟨y,_,ey⟩ := pick last p.finish.val (lEq ▸ pe)
  let a : A' := ⟨x,(left _).mpr (ex ▸ p.start.property)⟩
  let b : B' := ⟨y,(right _).mpr (ey ▸ p.finish.property)⟩
  have inject := SimpleGraph.Hom.mapEdgeSet.injective f inj
  have eqF (e : H.edgeSet) : e=first ↔ f.mapEdgeSet e=p.path.first := fEq ▸ inject.eq_iff.symm
  have eqL (e : H.edgeSet) : e=last ↔ f.mapEdgeSet e=p.path.last := lEq ▸ inject.eq_iff.symm
  have uses (e) : path.Uses e ↔ p.path.Uses (f.mapEdgeSet e) := or_congr (eqF e) (eqL e)
  let r : MarkedCrossing H A' B' := ⟨path,a,b,fun e w use => by
    let fw : A := ⟨f w.val,(left _).mp w.property⟩
    rw [←map_mem f inj,(p.left _ fw ((uses _).mp use)),←eqF]
    apply and_congr_left
    intro _
    exact ⟨fun h => Subtype.ext (inj (ex.trans (congrArg Subtype.val h))),
      fun h => Subtype.ext (ex.symm.trans (congrArg f (congrArg Subtype.val h)))⟩,
    fun e w use => by
    let fw : B := ⟨f w.val,(right _).mp w.property⟩
    rw [←map_mem f inj,(p.right _ fw ((uses _).mp use)),←eqL]
    apply and_congr_left
    intro _
    exact ⟨fun h => Subtype.ext (inj (ey.trans (congrArg Subtype.val h))),
      fun h => Subtype.ext (ey.symm.trans (congrArg f (congrArg Subtype.val h)))⟩⟩
  refine ⟨r,uses,fun w => ?_⟩
  change (_∈first.val ∨ _∈last.val) ↔ _
  rw [←map_mem f inj,←map_mem f inj,fEq,lEq]
  rfl

/-- Removing the initially completed high stars preserves every selected
physical path, its label pair, the load bound, and the incidences in the
two surviving cores. -/
theorem residual_physical_crossings [Fintype V] {D : ℕ} {Z : Finset V} {P : V → Finset (Fin (D+1))}
    (R : PhysicalCrossingTree G A B Z D P) (r : ℕ) (load : R.LoadAtMost r) :
    let A' := univ.filter (fun v : ↥Zᶜ => v.val∈A)
    let B' := univ.filter (fun v : ↥Zᶜ => v.val∈B)
    ∃ (T : SimpleGraph (Fin (D+1))) (_ : DecidableRel T.Adj) (_L : PathLabels T)
      (cross : T.edgeSet → MarkedCrossing (afterStars G Z) A' B'),
      T.Connected ∧ (∀ l, T.degree l≤3) ∧ (∀ v, (univ.filter (fun i => (cross i).path.Touches v)).card≤r) ∧
      (∀ i v l, (cross i).path.Touches v → l∈i.val → l∈P v.val) ∧
      (∀ e i j, (cross i).path.Uses e → (cross j).path.Uses e → i=j) ∧
      ∀ i j v l, (cross i).path.Touches v → (cross j).path.Touches v → l∈i.val → l∈j.val → i=j := by
  classical
  dsimp only
  let H := afterStars G Z
  let f : H →g G := ⟨Subtype.val,fun {_ _} h => h⟩
  let S (A : Finset V) := univ.filter (fun v : ↥Zᶜ => v.val∈A)
  have core (W : Finset V) (w : ↥Zᶜ) : w∈S W ↔ f w∈W := by change _ ↔ w.val∈W;simp [S]
  obtain ⟨T,dec,L,cross,conn,degs,loads,avoid,allowed,dis,separate⟩ := fixed_palette_crossings R r load
  have lift (i : T.edgeSet) := lift_crossing (cross i) f Subtype.val_injective (S A) (S B) (core A) (core B)
    (by
      intro e used
      obtain ⟨v,hv,hl⟩ := (cross i).path.meet
      have ve : v∈e.val := used.elim (fun h => h ▸ hv) (fun h => h ▸ hl)
      obtain ⟨w,pair⟩ := Sym2.mem_iff_exists.mp ve
      have clean (x) (hx : x∈e.val) : x∉Z := avoid i x ((cross i).path.touches_of_use used hx)
      let x : ↥Zᶜ := ⟨v,mem_compl.mpr (clean v ve)⟩
      let y : ↥Zᶜ := ⟨w,mem_compl.mpr (clean w (pair ▸ Sym2.mem_mk_right _ _))⟩
      have adj : H.Adj x y := G.mem_edgeSet.mp (pair ▸ e.property)
      exact ⟨⟨s(x,y),adj⟩,Subtype.ext pair.symm⟩)
  choose c uses touches using lift
  refine ⟨T,dec,L,c,conn,degs,?_,fun i v l h => allowed i v.val l ((touches _ _).mp h),
    fun e i j h g => dis (f.mapEdgeSet e) i j ((uses _ _).mp h) ((uses _ _).mp g),
    fun i j v l h g => separate i j v.val l ((touches _ _).mp h) ((touches _ _).mp g)⟩
  intro v
  have eq : univ.filter (fun i => (c i).path.Touches v)=univ.filter (fun i => (cross i).path.Touches v.val) :=
    filter_congr (fun i _ => touches i v)
  rw [eq];exact loads _
end Conformability.CrossingSelection
