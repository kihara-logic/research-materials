import V14
/- Tests for the exact scope of the definitions in the integrated release. -/
namespace Review
open HFSplit V14Comparison V14Audit HF14 Classical
open Nat.Partrec Nat.Partrec.Code
noncomputable section
set_option maxHeartbeats 1800000

/-- A single index can separate the two halting sets, even though their degrees agree. -/
theorem different_index : ∃ e, (∀ A, Jump A e) ∧ ¬diag e := by
  let P (p : Code × ℕ) := p.2 ≠ Encodable.encode p.1
  have hp : PrimrecPred P :=
    (Primrec.eq.comp Primrec.snd (Primrec.encode.comp Primrec.fst)).not
  obtain ⟨a,ha⟩ := re_code hp.computablePred.to_re
  obtain ⟨c,hc⟩ := fixed_point
    ((primrec₂_curry.comp (Primrec.const a) Primrec.encode).to_comp)
  let e := Encodable.encode c
  have dom (x) : (eval (Denumerable.ofNat Code e) x).Dom ↔ x ≠ e := by
    unfold e
    rw [Denumerable.ofNat_encode,← hc,eval_curry]
    exact ha (c,x)
  refine ⟨e,fun A => ?_,fun h => (dom e).mp h rfl⟩
  by_cases h : Encodable.encode (e,initial A 0) = e
  · refine ⟨1,(dom _).mpr fun h' => ?_⟩
    have hh := congrArg List.length (congrArg Prod.snd (Encodable.encode_injective (h'.trans h.symm)))
    simp [initial] at hh
  · exact ⟨0,(dom _).mpr h⟩

theorem halt_neq_diag : Halt ≠ diag := by
  obtain ⟨e,h,hn⟩ := different_index
  intro he
  have ha : Halt e := h empty
  exact hn (he ▸ ha)

/-- Any accepted prefix really is contained in the input graph, and conversely. -/
theorem prefix_inside (e σ) : onGraph (e,σ) ↔ partialGraph σ ∧
    ∃ τ, Runs e τ ∧ ∀ z, B τ z → B σ z := by
  constructor
  · rintro ⟨hg,m,hc,he⟩
    obtain ⟨τ,hτ⟩ := finite_image (L m).length (entry m)
    refine ⟨hg,τ,⟨m,hτ,he⟩,?_⟩
    intro z hz
    obtain ⟨j,hj,rfl⟩ := (hτ z).mp hz
    exact hc j hj
  · rintro ⟨hg,τ,⟨m,hτ,he⟩,hs⟩
    exact ⟨hg,m,fun i hi => hs _ ((hτ _).mpr ⟨i,hi,rfl⟩),he⟩

/-- A finite graph with just entry 1, and no entry 0. -/
theorem hole : ∃ σ, partialGraph σ ∧ (∀ i b, B σ (cell i b) ↔ i = 1 ∧ b = true) ∧
    (∀ l, covers l σ → (L l).length = 0) ∧ ¬ ∃ l, Log l σ := by
  obtain ⟨σ,hs⟩ := finite_image 1 (fun _ => cell 1 true)
  have mem (z) : B σ z ↔ z = cell 1 true :=
    (hs z).trans ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨0,by decide,h⟩⟩
  have one (i b) : B σ (cell i b) ↔ i = 1 ∧ b = true := by
    rw [mem]
    constructor
    · intro he
      obtain ⟨hx,hy⟩ := kp_inj he
      obtain ⟨hq,hnk⟩ := kp_inj hx
      have hi : i = 1 := by
        calc
          i = query (Q i) (N i) (K i) := (query_decode _).symm
          _ = query (Q 1) (N 1) (K 1) := by
            rw [ord_strict.injective hq,ord_strict.injective (kp_inj hnk).1,
              ord_strict.injective (kp_inj hnk).2]
          _ = 1 := query_decode _
      have hv : b.toNat = true.toNat := ord_strict.injective hy
      exact ⟨hi,by cases b <;> simp_all⟩
    · rintro ⟨rfl,rfl⟩;rfl
  have hc (l) (hl : covers l σ) : (L l).length = 0 := by
    by_contra! h
    exact Nat.zero_ne_one ((one 0 ((L l).getD 0 false)).mp (hl 0 (Nat.pos_of_ne_zero h))).1
  refine ⟨σ,⟨fun z hz => ⟨1,true,(mem _).mp hz⟩,fun i b c hb hc' =>
    ((one i b).mp hb).2.trans ((one i c).mp hc').2.symm⟩,one,hc,?_⟩
  rintro ⟨l,hl⟩
  have h0 := hc l fun i hi => (hl _).mpr ⟨i,hi,rfl⟩
  obtain ⟨i,hi,_⟩ := (hl _).mp ((one 1 true).mpr ⟨rfl,rfl⟩)
  omega

/-- This is a real difference of relations on records, not of the jump sets. -/
theorem graph_not_log : ∃ e σ, onGraph (e,σ) ∧ ¬ Runs e σ := by
  obtain ⟨σ,hs,_,_,hn⟩ := hole
  let e := Encodable.encode (Code.const 0)
  let l := Encodable.encode ([] : List Bool)
  have hl : L l = [] := by simp [l,L]
  refine ⟨e,σ,⟨hs,l,by simp [covers,hl],?_⟩,fun ⟨m,hm,_⟩ => hn ⟨m,hm⟩⟩
  simp [e,eval_const]

/-- Even when the existential halting conditions agree, a fixed record need not work. -/
theorem all_extensions_insufficient :
    ∃ e σ, partialGraph σ ∧ (∃ A, agrees σ A) ∧
      (∀ A, Jump A e) ∧ ¬ onGraph (e,σ) := by
  let P (p : ℕ × List Bool) := 0 < p.2.length
  have hp : PrimrecPred P := Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length.comp Primrec.snd)
  obtain ⟨a,ha⟩ := re_code hp.computablePred.to_re
  let e := Encodable.encode a
  have ok (l : List Bool) : (eval (Denumerable.ofNat Code e) (Encodable.encode (e,l))).Dom ↔
      0 < l.length := by
    rw [show Denumerable.ofNat Code e = a from Denumerable.ofNat_encode _]
    exact ha (e,l)
  obtain ⟨σ,hs,ho,hc,_⟩ := hole
  refine ⟨e,σ,hs,⟨fun _ => True,?_⟩,fun A => ⟨1,(ok _).mpr (by simp [initial])⟩,?_⟩
  · intro i b hb
    simp [bit,((ho i b).mp hb).2]
  · rintro ⟨_,m,hm,he⟩
    exact (Nat.ne_of_gt ((ok _).mp he)) (hc _ hm)

#print axioms different_index
#print axioms halt_neq_diag
#print axioms prefix_inside
#print axioms hole
#print axioms graph_not_log
#print axioms all_extensions_insufficient
end
end Review
