import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange314Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange314Table : List Erdos1011PriceWitness := [
  ⟨314, 2, 10, 6, 48⟩,
  ⟨314, 8, 10, 8, 48⟩,
  ⟨314, 10, 8, 8, 76⟩,
  ⟨314, 16, 8, 10, 48⟩,
  ⟨314, 18, 8, 10, 74⟩,
  ⟨314, 32, 8, 8, 50⟩,
  ⟨314, 34, 8, 8, 74⟩,
  ⟨314, 40, 8, 8, 76⟩,
  ⟨314, 42, 8, 10, 86⟩,
  ⟨314, 256, 8, 10, 48⟩,
  ⟨314, 258, 8, 10, 74⟩,
  ⟨314, 264, 8, 10, 74⟩,
  ⟨314, 266, 8, 10, 86⟩,
  ⟨314, 272, 8, 10, 74⟩,
  ⟨314, 274, 8, 10, 86⟩,
  ⟨314, 288, 8, 10, 74⟩,
  ⟨314, 290, 8, 10, 84⟩,
  ⟨314, 296, 8, 10, 86⟩,
  ⟨314, 298, 8, 10, 84⟩,
  ⟨315, 1, 8, 6, 52⟩,
  ⟨315, 2, 8, 6, 52⟩,
  ⟨315, 8, 8, 6, 52⟩,
  ⟨315, 9, 8, 8, 84⟩,
  ⟨315, 10, 8, 8, 86⟩,
  ⟨315, 16, 8, 8, 52⟩,
  ⟨315, 17, 6, 8, 86⟩,
  ⟨315, 18, 6, 8, 86⟩,
  ⟨315, 32, 8, 6, 52⟩,
  ⟨315, 33, 8, 8, 86⟩,
  ⟨315, 34, 8, 8, 84⟩,
  ⟨315, 40, 8, 8, 84⟩,
  ⟨315, 41, 8, 8, 104⟩,
  ⟨315, 42, 8, 8, 104⟩,
  ⟨315, 256, 8, 8, 52⟩,
  ⟨315, 257, 6, 8, 86⟩,
  ⟨315, 258, 6, 8, 86⟩,
  ⟨315, 264, 6, 8, 86⟩,
  ⟨315, 265, 6, 10, 100⟩,
  ⟨315, 266, 6, 10, 102⟩,
  ⟨315, 272, 6, 10, 78⟩,
  ⟨315, 273, 6, 10, 94⟩,
  ⟨315, 274, 6, 10, 94⟩,
  ⟨315, 288, 6, 8, 86⟩,
  ⟨315, 289, 6, 10, 102⟩,
  ⟨315, 290, 6, 10, 100⟩,
  ⟨315, 296, 6, 10, 100⟩,
  ⟨315, 297, 6, 10, 106⟩,
  ⟨315, 298, 6, 10, 106⟩,
  ⟨316, 4, 8, 8, 46⟩,
  ⟨316, 8, 8, 8, 46⟩,
  ⟨316, 16, 8, 8, 46⟩,
  ⟨316, 20, 8, 10, 72⟩,
  ⟨316, 32, 8, 8, 46⟩,
  ⟨316, 36, 8, 8, 72⟩,
  ⟨316, 40, 8, 10, 72⟩,
  ⟨316, 256, 8, 8, 46⟩,
  ⟨316, 260, 8, 10, 72⟩,
  ⟨316, 264, 8, 10, 72⟩,
  ⟨316, 272, 8, 10, 72⟩,
  ⟨316, 276, 8, 10, 86⟩,
  ⟨316, 288, 8, 10, 72⟩,
  ⟨316, 292, 8, 10, 84⟩,
  ⟨316, 296, 8, 10, 86⟩]

theorem erdos1011PriceS10A6L7EdgeRange314Keys : erdos1011PriceS10A6L7EdgeRange314Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange314Domain 314 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange314Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange314Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange314 {R J : Nat}
    (hR : 314 ≤ R ∧ R < 317) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange314Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange314Keys erdos1011PriceS10A6L7EdgeRange314Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange314
