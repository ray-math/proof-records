import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange805Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange805Table : List Erdos1011PriceWitness := [
  ⟨805, 1, 8, 6, 46⟩,
  ⟨805, 4, 8, 6, 48⟩,
  ⟨805, 5, 8, 6, 72⟩,
  ⟨805, 32, 8, 6, 48⟩,
  ⟨805, 33, 8, 6, 72⟩,
  ⟨805, 36, 8, 6, 72⟩,
  ⟨805, 37, 8, 8, 80⟩,
  ⟨805, 256, 8, 10, 46⟩,
  ⟨805, 257, 8, 8, 72⟩,
  ⟨805, 260, 8, 10, 72⟩,
  ⟨805, 261, 8, 10, 82⟩,
  ⟨805, 288, 8, 10, 72⟩,
  ⟨805, 289, 8, 10, 82⟩,
  ⟨805, 292, 8, 10, 82⟩,
  ⟨805, 293, 8, 10, 76⟩,
  ⟨805, 512, 8, 10, 46⟩,
  ⟨805, 513, 8, 8, 72⟩,
  ⟨805, 516, 8, 10, 72⟩,
  ⟨805, 517, 8, 10, 82⟩,
  ⟨805, 544, 8, 10, 72⟩,
  ⟨805, 545, 8, 10, 82⟩,
  ⟨805, 548, 8, 10, 82⟩,
  ⟨805, 549, 8, 10, 76⟩,
  ⟨805, 768, 6, 10, 64⟩,
  ⟨805, 769, 6, 10, 74⟩,
  ⟨805, 772, 4, 10, 74⟩,
  ⟨805, 773, 4, 10, 74⟩,
  ⟨805, 800, 4, 10, 74⟩,
  ⟨805, 801, 4, 10, 74⟩,
  ⟨805, 804, 4, 10, 68⟩,
  ⟨805, 805, 0, 12, 60⟩,
  ⟨806, 2, 8, 8, 40⟩,
  ⟨806, 4, 8, 8, 40⟩,
  ⟨806, 32, 8, 6, 40⟩,
  ⟨806, 34, 8, 8, 64⟩,
  ⟨806, 36, 8, 8, 64⟩,
  ⟨806, 256, 8, 8, 40⟩,
  ⟨806, 258, 8, 8, 68⟩,
  ⟨806, 260, 8, 8, 68⟩,
  ⟨806, 288, 8, 8, 66⟩,
  ⟨806, 290, 6, 10, 78⟩,
  ⟨806, 292, 6, 10, 78⟩,
  ⟨806, 512, 8, 8, 40⟩,
  ⟨806, 514, 8, 8, 68⟩,
  ⟨806, 516, 8, 8, 68⟩,
  ⟨806, 544, 8, 8, 66⟩,
  ⟨806, 546, 6, 10, 78⟩,
  ⟨806, 548, 6, 10, 78⟩,
  ⟨806, 768, 6, 10, 66⟩,
  ⟨806, 770, 6, 10, 76⟩,
  ⟨806, 772, 6, 10, 76⟩,
  ⟨806, 800, 6, 10, 76⟩,
  ⟨806, 802, 6, 10, 76⟩,
  ⟨806, 804, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange805Keys : erdos1011PriceS10A6L7EdgeRange805Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange805Domain 805 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange805Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange805Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange805 {R J : Nat}
    (hR : 805 ≤ R ∧ R < 807) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange805Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange805Keys erdos1011PriceS10A6L7EdgeRange805Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange805
