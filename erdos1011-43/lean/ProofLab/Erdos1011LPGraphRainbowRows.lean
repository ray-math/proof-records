import ProofLab.Erdos1011LPColouring
import ProofLab.Erdos1011LPOutsideCover

/- A candidate colouring either conflicts on an extra edge, or is a proper
   graph colouring admitting a rich support. This yields the LP rainbow row. -/

theorem erdos1011_lp_sum_map_nonneg {α : Type} (L : List α) (f : α → Int)
    (hf : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    have ha := hf a (by simp)
    have hb := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    omega

theorem erdos1011_lp_sum_map_one_of_member {α : Type} (L : List α) (f : α → Int)
    (hf : ∀ x ∈ L, 0 ≤ f x) {x : α} (hx : x ∈ L) (h1 : 1 ≤ f x) :
    1 ≤ (L.map f).sum := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    have ha := hf a (by simp)
    have hrest : ∀ y ∈ L, 0 ≤ f y := fun y hy => hf y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hl := erdos1011_lp_sum_map_nonneg L f hrest
      omega
    · have hl := ih hrest hx'
      omega

theorem erdos1011_lp_encode_actual_of_mem
    {s ell alpha : Nat} {E : Nat → Nat → Bool} {I : Finset (Fin s)}
    (hI : I ∈ erdos1011DecodeFamily s (erdos1011LPActualUniverse s ell alpha E).toFinset) :
    erdos1011Encode s I ∈ erdos1011LPActualUniverse s ell alpha E := by
  obtain ⟨m,hm,hdec⟩ := Finset.mem_image.mp hI
  rw [List.mem_toFinset] at hm
  have hU := (List.mem_filter.mp hm).1
  have hmlt := (erdos1011_mem_capUniverse hU).1
  rw [← hdec,erdos1011_encode_decode hmlt]
  exact hm

theorem erdos1011_lp_graph_rainbow_rows {s ell alpha : Nat}
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    {B : Finset (Finset (Fin s))}
    (hB : B ⊆ erdos1011DecodeFamily s
      (erdos1011LPActualUniverse s ell alpha (erdos1011LPGraphEdge ell K)).toFinset)
    (hrich : ∀ c : Fin s → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ B, Erdos1011Rainbow c I) :
    ∀ col ∈ erdos1011ColouringLists s,
      ((List.range ell).all (fun i =>
        col[i]! != col[if i + 1 < ell then i + 1 else 0]!) = true) →
      1 ≤ (((erdos1011CandPairs s ell).filter (fun e =>
            col[e.1]! == col[e.2]!)).countP
              (fun e => erdos1011LPGraphEdge ell K e.1 e.2) : Int) +
        (((erdos1011CapUniverse s ell alpha).filter
            (fun I => erdos1011IsRainbowMask s I col)).map
          (fun I => 1 - erdos1011LPKilled s ell (erdos1011LPGraphEdge ell K) I)).sum := by
  intro col hcol hcycle
  let C := (erdos1011CandPairs s ell).filter (fun e => col[e.1]! == col[e.2]!)
  let U := (erdos1011CapUniverse s ell alpha).filter (fun I => erdos1011IsRainbowMask s I col)
  let f := fun I => 1 - erdos1011LPKilled s ell (erdos1011LPGraphEdge ell K) I
  have hf : ∀ I ∈ U, 0 ≤ f I := by
    intro I _
    have h := erdos1011_killed_le_one s ell (erdos1011LPGraphEdge ell K) I
    dsimp [f]
    omega
  change 1 ≤ (C.countP (fun e => erdos1011LPGraphEdge ell K e.1 e.2) : Int) +
    (U.map f).sum
  by_cases hzero : C.countP (fun e => erdos1011LPGraphEdge ell K e.1 e.2) = 0
  · have hp := erdos1011_lp_proper_colouring hcol hcycle hzero
    obtain ⟨I,hI,hr⟩ := hrich (erdos1011LPColour hcol) hp
    have hm := erdos1011_lp_encode_actual_of_mem (hB hI)
    obtain ⟨hU,hkill⟩ := List.mem_filter.mp hm
    have hkill' : erdos1011LPKilled s ell (erdos1011LPGraphEdge ell K) (erdos1011Encode s I) = 0 := by
      simpa using hkill
    have hR := erdos1011_lp_rainbow_mask_of_rainbow hcol hr
    have hmem : erdos1011Encode s I ∈ U := List.mem_filter.mpr ⟨hU,hR⟩
    have h1 : 1 ≤ f (erdos1011Encode s I) := by simp [f,hkill']
    have hs := erdos1011_lp_sum_map_one_of_member U f hf hmem h1
    omega
  · have hs := erdos1011_lp_sum_map_nonneg U f hf
    omega

#print axioms erdos1011_lp_graph_rainbow_rows
