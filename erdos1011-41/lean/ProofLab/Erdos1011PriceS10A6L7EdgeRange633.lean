import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange633Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange633Table : List Erdos1011PriceWitness := [
  ⟨633, 1, 8, 6, 48⟩,
  ⟨633, 8, 8, 6, 48⟩,
  ⟨633, 9, 6, 8, 80⟩,
  ⟨633, 16, 8, 8, 48⟩,
  ⟨633, 17, 6, 8, 80⟩,
  ⟨633, 32, 8, 8, 48⟩,
  ⟨633, 33, 6, 8, 80⟩,
  ⟨633, 40, 6, 8, 80⟩,
  ⟨633, 41, 6, 8, 96⟩,
  ⟨633, 64, 8, 8, 48⟩,
  ⟨633, 72, 6, 8, 80⟩,
  ⟨633, 80, 6, 8, 80⟩,
  ⟨633, 512, 8, 8, 48⟩,
  ⟨633, 513, 6, 8, 80⟩,
  ⟨633, 520, 6, 8, 80⟩,
  ⟨633, 521, 6, 8, 96⟩,
  ⟨633, 528, 6, 8, 80⟩,
  ⟨633, 529, 6, 10, 96⟩,
  ⟨633, 544, 6, 8, 80⟩,
  ⟨633, 545, 6, 10, 96⟩,
  ⟨633, 552, 6, 10, 96⟩,
  ⟨633, 553, 6, 10, 102⟩,
  ⟨633, 576, 6, 8, 80⟩,
  ⟨633, 584, 6, 10, 96⟩,
  ⟨633, 592, 6, 10, 96⟩,
  ⟨634, 2, 8, 4, 52⟩,
  ⟨634, 8, 8, 6, 54⟩,
  ⟨634, 10, 8, 6, 86⟩,
  ⟨634, 16, 8, 8, 54⟩,
  ⟨634, 18, 8, 8, 86⟩,
  ⟨634, 32, 8, 8, 54⟩,
  ⟨634, 34, 8, 8, 86⟩,
  ⟨634, 40, 8, 8, 88⟩,
  ⟨634, 42, 8, 8, 106⟩,
  ⟨634, 64, 8, 6, 54⟩,
  ⟨634, 66, 8, 6, 86⟩,
  ⟨634, 72, 8, 8, 86⟩,
  ⟨634, 74, 8, 8, 104⟩,
  ⟨634, 80, 8, 8, 88⟩,
  ⟨634, 82, 8, 8, 106⟩,
  ⟨634, 512, 8, 8, 54⟩,
  ⟨634, 514, 8, 8, 86⟩,
  ⟨634, 520, 8, 8, 88⟩,
  ⟨634, 522, 8, 8, 106⟩,
  ⟨634, 528, 6, 10, 86⟩,
  ⟨634, 530, 6, 10, 102⟩,
  ⟨634, 544, 6, 10, 86⟩,
  ⟨634, 546, 6, 10, 102⟩,
  ⟨634, 552, 6, 10, 102⟩,
  ⟨634, 554, 6, 10, 108⟩,
  ⟨634, 576, 8, 8, 88⟩,
  ⟨634, 578, 8, 8, 106⟩,
  ⟨634, 584, 8, 10, 106⟩,
  ⟨634, 586, 8, 10, 110⟩,
  ⟨634, 592, 6, 10, 102⟩,
  ⟨634, 594, 6, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange633Keys : erdos1011PriceS10A6L7EdgeRange633Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange633Domain 633 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange633Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange633Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange633 {R J : Nat}
    (hR : 633 ≤ R ∧ R < 635) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange633Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange633Keys erdos1011PriceS10A6L7EdgeRange633Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange633
