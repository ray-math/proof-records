import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange701Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange701Table : List Erdos1011PriceWitness := [
  ⟨701, 1, 6, 2, 48⟩,
  ⟨701, 4, 6, 4, 50⟩,
  ⟨701, 5, 6, 4, 80⟩,
  ⟨701, 8, 6, 6, 50⟩,
  ⟨701, 9, 6, 6, 80⟩,
  ⟨701, 16, 6, 6, 50⟩,
  ⟨701, 17, 6, 6, 80⟩,
  ⟨701, 20, 6, 6, 82⟩,
  ⟨701, 21, 6, 6, 102⟩,
  ⟨701, 32, 6, 4, 50⟩,
  ⟨701, 33, 6, 4, 80⟩,
  ⟨701, 36, 6, 6, 80⟩,
  ⟨701, 37, 6, 6, 100⟩,
  ⟨701, 40, 6, 6, 82⟩,
  ⟨701, 41, 6, 6, 102⟩,
  ⟨701, 128, 6, 6, 50⟩,
  ⟨701, 129, 6, 6, 80⟩,
  ⟨701, 132, 6, 6, 82⟩,
  ⟨701, 133, 6, 6, 102⟩,
  ⟨701, 136, 5, 8, 82⟩,
  ⟨701, 137, 4, 8, 100⟩,
  ⟨701, 144, 5, 8, 82⟩,
  ⟨701, 145, 4, 8, 100⟩,
  ⟨701, 148, 4, 8, 100⟩,
  ⟨701, 149, 4, 8, 110⟩,
  ⟨701, 160, 6, 6, 82⟩,
  ⟨701, 161, 6, 6, 102⟩,
  ⟨701, 164, 5, 8, 102⟩,
  ⟨701, 165, 5, 8, 112⟩,
  ⟨701, 168, 4, 8, 100⟩,
  ⟨701, 169, 4, 8, 110⟩,
  ⟨701, 512, 6, 6, 50⟩,
  ⟨701, 513, 6, 6, 80⟩,
  ⟨701, 516, 6, 6, 82⟩,
  ⟨701, 517, 6, 6, 102⟩,
  ⟨701, 520, 5, 8, 82⟩,
  ⟨701, 521, 4, 8, 100⟩,
  ⟨701, 528, 5, 8, 82⟩,
  ⟨701, 529, 4, 8, 100⟩,
  ⟨701, 532, 4, 8, 100⟩,
  ⟨701, 533, 4, 8, 110⟩,
  ⟨701, 544, 6, 6, 82⟩,
  ⟨701, 545, 6, 6, 102⟩,
  ⟨701, 548, 5, 8, 102⟩,
  ⟨701, 549, 5, 8, 112⟩,
  ⟨701, 552, 4, 8, 100⟩,
  ⟨701, 553, 4, 8, 110⟩,
  ⟨701, 640, 4, 8, 82⟩,
  ⟨701, 641, 4, 8, 98⟩,
  ⟨701, 644, 4, 8, 98⟩,
  ⟨701, 645, 4, 8, 108⟩,
  ⟨701, 648, 4, 10, 94⟩,
  ⟨701, 649, 4, 10, 104⟩,
  ⟨701, 656, 4, 10, 94⟩,
  ⟨701, 657, 4, 10, 104⟩,
  ⟨701, 660, 4, 10, 104⟩,
  ⟨701, 661, 4, 10, 108⟩,
  ⟨701, 672, 4, 8, 98⟩,
  ⟨701, 673, 4, 8, 108⟩,
  ⟨701, 676, 4, 8, 108⟩,
  ⟨701, 677, 4, 10, 112⟩,
  ⟨701, 680, 4, 10, 104⟩,
  ⟨701, 681, 4, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange701Keys : erdos1011PriceS10A6L7EdgeRange701Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange701Domain 701 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange701Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange701Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange701 {R J : Nat}
    (hR : 701 ≤ R ∧ R < 702) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange701Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange701Keys erdos1011PriceS10A6L7EdgeRange701Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange701
