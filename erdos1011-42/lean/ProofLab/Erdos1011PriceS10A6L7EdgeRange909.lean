import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange909Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange909Table : List Erdos1011PriceWitness := [
  ⟨909, 1, 6, 4, 40⟩,
  ⟨909, 4, 6, 4, 42⟩,
  ⟨909, 5, 6, 6, 66⟩,
  ⟨909, 8, 6, 6, 42⟩,
  ⟨909, 9, 6, 6, 66⟩,
  ⟨909, 128, 6, 6, 42⟩,
  ⟨909, 129, 6, 6, 66⟩,
  ⟨909, 132, 6, 6, 68⟩,
  ⟨909, 133, 6, 8, 82⟩,
  ⟨909, 136, 6, 8, 68⟩,
  ⟨909, 137, 6, 8, 82⟩,
  ⟨909, 256, 6, 6, 42⟩,
  ⟨909, 257, 6, 6, 66⟩,
  ⟨909, 260, 6, 6, 68⟩,
  ⟨909, 261, 6, 8, 82⟩,
  ⟨909, 264, 6, 8, 68⟩,
  ⟨909, 265, 6, 8, 82⟩,
  ⟨909, 384, 4, 8, 68⟩,
  ⟨909, 385, 4, 8, 80⟩,
  ⟨909, 388, 4, 8, 80⟩,
  ⟨909, 389, 4, 8, 88⟩,
  ⟨909, 392, 4, 8, 80⟩,
  ⟨909, 393, 4, 8, 86⟩,
  ⟨909, 512, 6, 6, 42⟩,
  ⟨909, 513, 6, 6, 66⟩,
  ⟨909, 516, 6, 6, 68⟩,
  ⟨909, 517, 6, 8, 82⟩,
  ⟨909, 520, 6, 8, 68⟩,
  ⟨909, 521, 6, 8, 82⟩,
  ⟨909, 640, 4, 8, 68⟩,
  ⟨909, 641, 4, 8, 80⟩,
  ⟨909, 644, 4, 8, 80⟩,
  ⟨909, 645, 4, 8, 88⟩,
  ⟨909, 648, 4, 8, 80⟩,
  ⟨909, 649, 4, 8, 86⟩,
  ⟨909, 768, 4, 8, 68⟩,
  ⟨909, 769, 4, 8, 80⟩,
  ⟨909, 772, 4, 8, 80⟩,
  ⟨909, 773, 4, 8, 88⟩,
  ⟨909, 776, 4, 8, 80⟩,
  ⟨909, 777, 4, 8, 86⟩,
  ⟨909, 896, 4, 10, 74⟩,
  ⟨909, 897, 4, 10, 80⟩,
  ⟨909, 900, 3, 10, 79⟩,
  ⟨909, 901, 2, 10, 82⟩,
  ⟨909, 904, 3, 10, 78⟩,
  ⟨909, 905, 2, 10, 78⟩]

theorem erdos1011PriceS10A6L7EdgeRange909Keys : erdos1011PriceS10A6L7EdgeRange909Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange909Domain 909 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange909Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange909Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange909 {R J : Nat}
    (hR : 909 ≤ R ∧ R < 910) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange909Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange909Keys erdos1011PriceS10A6L7EdgeRange909Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange909
